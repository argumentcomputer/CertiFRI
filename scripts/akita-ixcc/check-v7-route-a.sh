#!/usr/bin/env bash
# Check the v7 byte, eligibility and typed-oracle equivalences against the selected Ix checkout.
set -euo pipefail
if [[ $# != 1 && ! ( $# == 3 && ( $2 == --export-recorded || $2 == --export-prefix || $2 == --export-physical || $2 == --export-theorem || $2 == --export-base ) ) ]]; then
  printf 'usage: %s IX_ROOT [{--export-recorded|--export-prefix|--export-physical|--export-theorem|--export-base} NEW_DIRECTORY]\n' "$0" >&2
  exit 2
fi
src=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
root=$(cd "$src/../.." && pwd -P)
ix=$(cd "$1" && pwd -P)
if [[ $# == 3 ]]; then
  mkdir -- "$3"
  export_dir=$(cd "$3" && pwd -P)
fi
for path in Ix/Cert/Akita/Admission.lean Tests/Ix/Cert/AkitaAdmission.lean Scripts/KernelReplay.lean; do
  [[ -f "$ix/$path" ]] || { printf 'Missing Ix file %s\n' "$ix/$path" >&2; exit 2; }
done
cmp "$root/lean-toolchain" "$ix/lean-toolchain"
cmp "$root/Proofs/lean-toolchain" "$ix/lean-toolchain"
(
  cd "$ix"
  lake build +Ix.Cert.Akita.Admission +Tests.Ix.Cert.AkitaAdmission +Ix.Cert.MultiStark.StarkKey
  lake env lean -DwarningAsError=true -DautoImplicit=false Ix/Cert/Akita/Admission.lean
  lake env lean -DwarningAsError=true -DautoImplicit=false Tests/Ix/Cert/AkitaAdmission.lean
  lake env lean --run Scripts/KernelReplay.lean --worker-strict \
    Ix.Cert.Akita.Admission Tests.Ix.Cert.AkitaAdmission
)
(
  cd "$root/Proofs"
  lake build CryptixProofs.CertiAkita.V7PortBound CryptixProofs.CertiAkita.V7DuplexReplay \
    CryptixProofs.CertiAkita.V7DuplexBatch \
    CryptixProofs.CertiAkita.V7WireDynamic CryptixProofs.CertiAkita.V7WireHybrid \
    CryptixProofs.CertiAkita.V7MainPort CryptixProofs.CertiAkita.V7PcsPartPrice \
    CryptixProofs.CertiAkita.V7RecoverPort CryptixProofs.CertiAkita.V7RecordLog \
    CryptixProofs.CertiAkita.V7NarrowMeter \
    CryptixProofs.CertiAkita.V7Prefix CryptixProofs.CertiAkita.V7Guard \
    CryptixProofs.CertiAkita.OuterHash CryptixProofs.CertiFRI.P3.WireRoundTrip \
    Cryptix.CertiAkita.V7Transport Cryptix.CertiBlake2b.P3Bridge
)
proof_path=$(cd "$root/Proofs" && lake env printenv LEAN_PATH)
ix_path=$(cd "$ix" && lake env printenv LEAN_PATH)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$proof_path:$ix_path"
modules=(
  CheckBinding CheckBindingHash CheckBindingTraceBytes CheckBindingTraceRounds
  CheckBindingTraceFeed CheckBindingTraceConnect CheckBindingTrace CheckBindingWireBytes
  CheckBindingWireRange CheckBindingWireDecode CheckBindingWireCodec CheckBindingWireCells
  CheckBindingWire CheckV7KeyDigest CheckV7KeyFields CheckV7KeyDecoded CheckV7KeyMeta
  CheckV7Key CheckV7KeyTest CheckV7BudgetTest CheckV7Raw CheckV7One CheckV7OneShape
  CheckV7OneOpening CheckV7Degree CheckV7Core CheckV7FixedDegree CheckV7Prefix CheckV7Envelope
  CheckV7EnvelopePolicy CheckV7HeaderGates CheckV7ActivityGates CheckV7ActivityGatesTest
  CheckV7Direct CheckV7Front CheckV7Profile CheckV7Admission CheckV7Execution CheckV7Game
  CheckV7Certificate CheckV7Audit CheckDeploymentLayout CheckDeployment CheckDeploymentTest
  CheckWorkload CheckWorkloadMeter CheckWorkloadTest CheckWorkloadCertificate CheckWorkloadAudit
  CheckV7Port CheckV7PortAudit
  CheckV7Packed CheckV7PackedJoint CheckV7PackedMeter CheckV7PackedCertificate CheckV7PackedAudit
  CheckV7Wire CheckV7WireStage CheckV7WireMeter CheckV7Reduced
  CheckV7WireBounds CheckV7WireCertificate CheckV7WireAudit
  CheckV7PrefixCost CheckV7PrefixBounds CheckV7PrefixPort CheckV7PrefixCostAudit
  CheckV7PrefixPcs CheckV7PrefixCertificate CheckV7PrefixAudit
  CheckV7RecordedCost CheckV7RecordedBounds CheckV7RecordedCertificate CheckV7RecordedAudit
)
cd "$ix"
for mod in "${modules[@]}"; do
  printf 'Checking %s\n' "$mod"
  lean -DwarningAsError=true -DautoImplicit=false -R "$src" \
    -o "$work/$mod.olean" "$src/$mod.lean"
done
lean --run Scripts/KernelReplay.lean --worker-strict "${modules[@]}"
printf 'Checked %s cross-package modules. Row authentication and the matrix bound remain open.\n' "${#modules[@]}"
if [[ $# == 3 ]]; then
  bash "$src/export-v7-theorem.sh" "$ix" "$work" "$export_dir" "$2"
fi
