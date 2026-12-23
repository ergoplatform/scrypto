package scorex.crypto.hash

import scorex.util.encode.Base16

class Blake2b256Specification extends HashTest {

  hashCheckString(Blake2b256,
    Map(
      "" -> "0e5751c026e543b2e8ab2eb06099daa1d1e5df47778f7787faab45cdf12fe3a8",
      "abc" -> "bddd813c634239723171ef3fee98579b94964e3bb1cb3e427262c8c068d52319"
    )
  )

  property("Blake2b256 hashes an input of one million bytes") {
    val data = Array.tabulate(1000000)(_.toByte)
    Base16.encode(Blake2b256.hash(data)) shouldBe "fa1130d8ba8a4c5a0e6f4f4cd2d1380cb9222abdf62070f8021b34ddd724921b"
  }

}
