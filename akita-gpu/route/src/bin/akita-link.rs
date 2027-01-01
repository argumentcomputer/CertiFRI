//! CPU prover for linked public verifier openings.
use ix_prover_akita::{link_source as src, Result};
use std::{env, ffi::OsString, path::Path};
use whir_prover::akita_trace::wide::{WideInstance, WideMachine};

const USAGE: &str = concat!(
    "akita-link (begin|finish) DIRECTORY --hop25 ROOT_KEY CLAIMS NARROW_KEY PROOF NARROW_CLAIMS\n",
    "       akita-link (begin|finish) DIRECTORY --direct VK PROOF CLAIMS PIN_FILE\n",
    "       akita-link (verify|controls) DIRECTORY (a|c) ROOT_KEY ROOT_CLAIMS",
);

fn load(args: &[OsString]) -> Result<WideInstance> {
    let read = |arg: &OsString, limit| src::read(Path::new(arg), limit);
    match args {
        [flag, root, claims, vk, proof, narrow] if flag == "--hop25" => Ok(WideInstance::hop25(
            &read(root, 1 << 24)?,
            &read(claims, 160)?,
            &read(vk, 1 << 24)?,
            &read(proof, 1 << 28)?,
            &read(narrow, 176)?,
        )?),
        [flag, vk, proof, claims, pin] if flag == "--direct" => Ok(WideInstance::direct(
            &read(vk, 1 << 24)?,
            &read(proof, 1 << 28)?,
            &read(claims, 160)?,
            &read(pin, 64)?[..].try_into()?,
        )?),
        _ => Err(USAGE.into()),
    }
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [command, dir, inputs @ ..] = args.as_slice() else {
        return Err(USAGE.into());
    };
    match command.to_str() {
        Some("begin") => src::start(&load(inputs)?, Path::new(dir)),
        Some("finish") => src::finish(&load(inputs)?, Path::new(dir)),
        Some("verify" | "controls") => {
            let [machine, key, claims] = inputs else {
                return Err(USAGE.into());
            };
            let mode = match machine.to_str() {
                Some("a") => WideMachine::FixedA,
                Some("c") => WideMachine::FixedC,
                _ => return Err(USAGE.into()),
            };
            let key = src::read(Path::new(key), 1 << 24)?;
            let claims = src::read(Path::new(claims), 160)?;
            let digest = mode.output_digest(&key, &claims)?;
            src::verify(Path::new(dir), mode, &key, &digest, command == "controls")
        }
        _ => Err(USAGE.into()),
    }
}
