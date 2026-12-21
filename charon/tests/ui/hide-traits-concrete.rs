//@ charon-args=--hide-traits=crate::Codec
//! A hidden trait used through concrete implementations: its provided method becomes a free opaque
//! function generic over `Self`, without the `Self: Codec` clause; the items of its implementation
//! become free items named after the implementing type; neither the trait nor its implementation is
//! translated.
pub trait Codec {
    type Token<'a>
    where
        Self: 'a;
    const TAG: [u8; 4];
    fn tokenize(&self) -> Self::Token<'_>;
    fn encode(&self) -> Vec<u8> {
        Self::TAG.to_vec()
    }
    fn decode(data: &[u8]) -> Option<Self>
    where
        Self: Sized;
}

pub struct Unauthorized;

impl Codec for Unauthorized {
    type Token<'a> = &'a [u8];
    const TAG: [u8; 4] = [1, 2, 3, 4];
    fn tokenize(&self) -> &[u8] {
        &[]
    }
    fn decode(data: &[u8]) -> Option<Self> {
        if data.is_empty() { None } else { Some(Unauthorized) }
    }
}

pub fn revert() -> Vec<u8> {
    Unauthorized.encode()
}

pub fn decode(data: &[u8]) -> Option<Unauthorized> {
    Unauthorized::decode(data)
}

pub fn tag() -> [u8; 4] {
    Unauthorized::TAG
}

pub fn starts_with_tag(data: &[u8]) -> bool {
    data.get(..4) == Some(Unauthorized::TAG.as_slice())
}
