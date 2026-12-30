//! Keep zkML payloads distinct from both reserved Ix CertiAkita routes.

use zkml_whir::{
    HEADER_JAGGED_PCS, HEADER_OPEN_WEIGHT, HEADER_PRIVATE_WEIGHT, HEADER_THALER_BATCHED,
    HEADER_THALER_OPEN, HEADER_THALER_PRIVATE, HEADER_WEIGHT_BINDING,
};

#[test]
fn zkml_keeps_its_seven_slots_before_certiakita() {
    let headers = [
        HEADER_OPEN_WEIGHT,
        HEADER_PRIVATE_WEIGHT,
        HEADER_THALER_OPEN,
        HEADER_THALER_PRIVATE,
        HEADER_THALER_BATCHED,
        HEADER_JAGGED_PCS,
        HEADER_WEIGHT_BINDING,
    ];
    for (header, sub) in headers.iter().zip(0x06..=0x0c) {
        assert_eq!(*header, [0xf9, sub, 0, 6]);
        assert!(!matches!(header[..2], [0xf9, 0x0d | 0x0e]));
    }
}
