# Homebrew formula template for ILVM (rendered automatically by `.github/workflows/release.yml`)
class Ilvm < Formula
  desc "Zero-intrusion code-first formal state-machine verifier, multi-language AST/CFG radar & Lean 4 proof exporter"
  homepage "https://github.com/hrhrng/ilvm"
  version "__VERSION__"
  license "MIT"

  on_macos do
    if Hardware::CPU.arm?
      url "https://github.com/hrhrng/ilvm/releases/download/v__VERSION__/ilvm-aarch64-apple-darwin.tar.gz"
      sha256 "__SHA256_DARWIN_ARM64__"
    else
      url "https://github.com/hrhrng/ilvm/releases/download/v__VERSION__/ilvm-x86_64-apple-darwin.tar.gz"
      sha256 "__SHA256_DARWIN_X64__"
    end
  end

  on_linux do
    if Hardware::CPU.arm?
      url "https://github.com/hrhrng/ilvm/releases/download/v__VERSION__/ilvm-aarch64-unknown-linux-gnu.tar.gz"
      sha256 "__SHA256_LINUX_ARM64__"
    else
      url "https://github.com/hrhrng/ilvm/releases/download/v__VERSION__/ilvm-x86_64-unknown-linux-gnu.tar.gz"
      sha256 "__SHA256_LINUX_X64__"
    end
  end

  def install
    bin.install "ilvm"
  end

  test do
    assert_match "ilvm", shell_output("#{bin}/ilvm --version")
  end
end
