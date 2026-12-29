import OMAReductions.R_oeis_a230107_R3_H1_R1

/-
本文件改编自 Woohyuk Cho 的 Exactly three digital rivers in base ten
https://doi.org/10.5281/zenodo.25549638 ，DigitalRivers-Companion 中的 Lean 证明。
仅保留本分支所需的模块，展开局部记号并适配 Mathlib。
MIT License

Copyright (c) 2026 Woohyuk Cho

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Classification.Decimal.Cell.Data
-- increments、rates 和 schedule 按位存放整数表。下文逐段检查这些表满足的各项不等式。
namespace Classification.Decimal.Cell

def increments : Nat :=
  0x9238a181f79d71b8e28607de75c6da8a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d28e28607de75c6da8a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134918a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49a6585d65544d28e28607de75c6da8a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134918a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894596175955134918a181f79d71b6998607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2484185d65544d24508607de75c6da65881f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073d759551349140f81f79d71b6996177de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c63965544d24503ce7de75c6da6585d679d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718535551349140f38d79d71b69961759575c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61443144d24503ce34c75c6da6585d655471b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b28920718510351349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032d349140f38d30b71b6996175955136da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b28920718510351349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c24d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c22924503ce34c2ca6da6585d65544d26996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2896996175955134916585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca2486585d65544d245061759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b28920761759551349140f5d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c65d65544d24503ce59551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718559551349140f38d5544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c61445544d24503ce34c51349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b28920718510351349140f38d30b4d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c24d24503ce34c2ca49140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c228920718510308149140f38d30b2894503ce34c2ca24840f38d30b2892073ce34c2ca2481c638d30b28920718534c2ca2481c614430b2892071851032ca2481c61440c22892071851030812481c61440c2040

def ceiling (x : Nat) := x+(increments >>> (6*x))%64

def rates : Nat :=
  0x2af16ad2c99eb838357398976192c23ab034f94d172d21ba23cec16fa674a0d2d306593c52c88a64383c8bd81a7d2e8b96c44511f5e237db90f870106cb1082f8d7214cde2091a1303fb6841bdfda0c31ef0555d882558ec1056e80726050320a2015e4700993f00430b901d55100cd538059d480274cf01131a80785bc034a8201709900a14280468d401eddc00d810005e8700295b001217e007ea700376900183e000a9b2004a3d00207b000e35c006378002b8400130a0008544003a4e001982000b290004e2000222e000ef400068a8002dc80014080008c30003d58001ad8000bbe00052300023f0000fbc0006e200030300015100009380004080001c30000c5800056800025c000108000073800032800016200009b00004380001d80000d000005b000027800011400007800003500001700000a000004600001f00000d800005c000028000012000008000003800001800000a000004800002000000e00000600000280000100000080000030000018000008000004000002

def half (k : Nat) := (rates >>> (k*25))%33554432

def schedule : Nat :=
  0x202a6080a98202a6080a98202a60809d6a0275a809d6a0139080106a0041a800fc2003f0800fc2003f07fef19ff4507fd141ff4507fd141fc9c47f2711fc9c47f2711fc9c47f05c1fc1707f05c1fc1707e5ae9f96ba7e5ae9f96ba7da849f6a127da849f52147ca541f29507c3e51efb047abb59eac427ab109e8f967a3e59e6c5679b159e6c2c79b0b1e6c2c79b0b1e4368790da1e320078c801e29ac78a6b1e29ac78a6b1e29ac78a6b1e0912782449e0912782449def5677bd59def5677bd59dd60876f131dbc4c76f131da0f67683d9da0f6767801d780874f5e9d3d5074f541ce66a72f5f1c9a3c7268f1c9a12726849c714e71c539c714e715e49c5792715e49c432c710cb1c432c710cb1c2596709659c1d3c7074f1c1d3c7074f1c0082700209c0082700209be2ec6f8bb1be2ec6f8bb1bc62c6ea259ba8966ea259ba8966e4521b91486e2319b178c6c5e31b17166ba3d1a85786a1539a854e697229a5c8a697229a2e6868b9a1a2e68684349a10d26841719f98467e6119f98467e6119f9846788e99e23a6788e99e23a66b5599ad5666b5599ad5666b5599ad5666b5599ad5666b55996aac65aab196aac65aab192de064b7819248e63bea98b2de62cb798a2a261b6f97fc0e5fee617fb985f35d97cd765eceb17b3ac5e6249798925e6249798925d6f1975bc65d6f1975bc65d37e974dfa5cf99173e645cf99173e645c12d9704b65c12d9704b65b9d516e7545b9d516e7545ae2216acf25ab3c96acf25a0f11675de59d7796644c58af795ef465750b15d42c55b5695157453eea94fbaa5382414e090528f114a3c4528f114982e5219894866251e6f9479be51e6f9479be50c9f14327c50c9f14327c5052c9414b2503eb940fae503eb9404764f3c013cf004f3c013cf004eb0c9377f04ddfc1377f04ddfc1355224d5489348664a7c6129f184a7ac1274aa4780b11c5124714491884646211917b2045790115e40457901116fe43e4d10f93443d0c10f43043d0c10f430439a890e6a2439a890e6a2439a890774841dd210774841dd21077484192d9064b64192d9064b640166100598401661005983e8870fa21c3e8870f672a3caf5cf2bd73b5ec0ea53637ee00dfb1837ec60dd112374448d6c0635b018d6702359c08d6702359c08d2baf349d70cea1a33a868cd788335e20cd788335e20cd788335e20ca9c33295c0ca5703295c0c559c315670c559c315670c33c02f8fb0be3ec2f8fb0ba63c2e98f0ba63c2e6a10b61922b2258ac3922b0e48a06a22707e095cec2573b0957e8255fa091c95247254918422321b88c86e2321b88c36a22f2d88bcb622f2d88bcb622f2d884682211a0884682211a088417e2105f88417e20ded481c412018ac8062b2018ac784df1e137c784df1dd3dc718031c600c6dc421b55a0678fe1970b8611ac17e3c04b95412d1404ad9c11e3f4474aa11d2a8474aa10e8d443a3510a1c0427b71056a43ebe40f64743a6b00e9ac0393e90d5e58344cf0d091c2fd2e0ba99c2cc310a57702831509ca9c2453d0833fc1fc91074cf8198d205d674165b5051df80ebcf0334000aa3a01964002b1b0028100006800000000000

def credit (j : Nat) := (schedule >>> (j*22))%4194304
def fee (x : Nat) := credit (x/24)
def top (j : Nat) := (j+1)*24-1
def goal : Nat := 2108000
def index (b n : Nat) := b+(n/10+n%10)

def run (b : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool)
    (fun x p => decide (fee x ≤ p))
    (fun n next x p =>
      if goal ≤ p then true else
      let k := index b n
      let v := ceiling x+k
      if v<53 then true
      else if 10053 ≤ v then decide (goal ≤ p+half k)
      else next (v-53) (p+2*half k))

def round (x b q n : Nat) := x-(x+b+q+8*(100-n))%9

def phases : List Nat := [1,2,4,5,7,8]

def fullCheck (j : Nat) :=
  (credit j== credit (j+1)) ||
  (List.range 104).all (fun b => phases.all fun q =>
    run b 100 (round (top j) b q 100) (credit j))

def startCheck (n : Nat) :=
  (List.range 104).all fun b =>
    let k := index b n
    decide (104 ≤ k) || phases.all fun q =>
      run b n (round (19+k) b q n) (half k)

theorem tableEq : Classical.choose OMA.R_oeis_a230107_R3_H1_R1.tableSpec =
    (startCheck, fullCheck) :=
  Classical.choose_spec OMA.R_oeis_a230107_R3_H1_R1.tableSpec
      increments rfl ceiling rfl rates rfl half rfl
      schedule rfl credit rfl fee rfl top rfl
      goal rfl index rfl run rfl round rfl
      phases rfl fullCheck rfl startCheck rfl

end Classification.Decimal.Cell

namespace Classification.Decimal.Cell

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_0 : (List.range' 0 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_1 : (List.range' 2 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_2 : (List.range' 4 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_3 : (List.range' 6 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_4 : (List.range' 8 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_5 : (List.range' 10 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_6 : (List.range' 12 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_7 : (List.range' 14 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_8 : (List.range' 16 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_9 : (List.range' 18 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_10 : (List.range' 20 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_11 : (List.range' 22 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_12 : (List.range' 24 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_13 : (List.range' 26 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_14 : (List.range' 28 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_15 : (List.range' 30 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_16 : (List.range' 32 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_17 : (List.range' 34 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_18 : (List.range' 36 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_19 : (List.range' 38 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_20 : (List.range' 40 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_21 : (List.range' 42 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_22 : (List.range' 44 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_23 : (List.range' 46 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_24 : (List.range' 48 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_25 : (List.range' 50 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_26 : (List.range' 52 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_27 : (List.range' 54 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_28 : (List.range' 56 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_29 : (List.range' 58 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_30 : (List.range' 60 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_31 : (List.range' 62 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_32 : (List.range' 64 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_33 : (List.range' 66 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_34 : (List.range' 68 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_35 : (List.range' 70 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_36 : (List.range' 72 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_37 : (List.range' 74 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_38 : (List.range' 76 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_39 : (List.range' 78 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_40 : (List.range' 80 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_41 : (List.range' 82 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_42 : (List.range' 84 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_43 : (List.range' 86 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_44 : (List.range' 88 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_45 : (List.range' 90 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_46 : (List.range' 92 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_47 : (List.range' 94 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_48 : (List.range' 96 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_49 : (List.range' 98 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_50 : (List.range' 100 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_51 : (List.range' 102 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_52 : (List.range' 104 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_53 : (List.range' 106 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_54 : (List.range' 108 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_55 : (List.range' 110 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_56 : (List.range' 112 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_57 : (List.range' 114 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_58 : (List.range' 116 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_59 : (List.range' 118 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_60 : (List.range' 120 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_61 : (List.range' 122 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_62 : (List.range' 124 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_63 : (List.range' 126 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_64 : (List.range' 128 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_65 : (List.range' 130 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_66 : (List.range' 132 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_67 : (List.range' 134 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_68 : (List.range' 136 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_69 : (List.range' 138 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_70 : (List.range' 140 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_71 : (List.range' 142 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_72 : (List.range' 144 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_73 : (List.range' 146 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_74 : (List.range' 148 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_75 : (List.range' 150 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_76 : (List.range' 152 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_77 : (List.range' 154 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_78 : (List.range' 156 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_79 : (List.range' 158 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_80 : (List.range' 160 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_81 : (List.range' 162 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_82 : (List.range' 164 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_83 : (List.range' 166 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_84 : (List.range' 168 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_85 : (List.range' 170 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_86 : (List.range' 172 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_87 : (List.range' 174 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_88 : (List.range' 176 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_89 : (List.range' 178 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_90 : (List.range' 180 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_91 : (List.range' 182 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_92 : (List.range' 184 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_93 : (List.range' 186 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_94 : (List.range' 188 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_95 : (List.range' 190 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_96 : (List.range' 192 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_97 : (List.range' 194 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_98 : (List.range' 196 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_99 : (List.range' 198 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_100 : (List.range' 200 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_101 : (List.range' 202 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_102 : (List.range' 204 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_103 : (List.range' 206 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem batch : (List.range 208).all fullCheck = true := by
  have e : List.range 208 =
    List.range' 0 2 ++
    List.range' 2 2 ++
    List.range' 4 2 ++
    List.range' 6 2 ++
    List.range' 8 2 ++
    List.range' 10 2 ++
    List.range' 12 2 ++
    List.range' 14 2 ++
    List.range' 16 2 ++
    List.range' 18 2 ++
    List.range' 20 2 ++
    List.range' 22 2 ++
    List.range' 24 2 ++
    List.range' 26 2 ++
    List.range' 28 2 ++
    List.range' 30 2 ++
    List.range' 32 2 ++
    List.range' 34 2 ++
    List.range' 36 2 ++
    List.range' 38 2 ++
    List.range' 40 2 ++
    List.range' 42 2 ++
    List.range' 44 2 ++
    List.range' 46 2 ++
    List.range' 48 2 ++
    List.range' 50 2 ++
    List.range' 52 2 ++
    List.range' 54 2 ++
    List.range' 56 2 ++
    List.range' 58 2 ++
    List.range' 60 2 ++
    List.range' 62 2 ++
    List.range' 64 2 ++
    List.range' 66 2 ++
    List.range' 68 2 ++
    List.range' 70 2 ++
    List.range' 72 2 ++
    List.range' 74 2 ++
    List.range' 76 2 ++
    List.range' 78 2 ++
    List.range' 80 2 ++
    List.range' 82 2 ++
    List.range' 84 2 ++
    List.range' 86 2 ++
    List.range' 88 2 ++
    List.range' 90 2 ++
    List.range' 92 2 ++
    List.range' 94 2 ++
    List.range' 96 2 ++
    List.range' 98 2 ++
    List.range' 100 2 ++
    List.range' 102 2 ++
    List.range' 104 2 ++
    List.range' 106 2 ++
    List.range' 108 2 ++
    List.range' 110 2 ++
    List.range' 112 2 ++
    List.range' 114 2 ++
    List.range' 116 2 ++
    List.range' 118 2 ++
    List.range' 120 2 ++
    List.range' 122 2 ++
    List.range' 124 2 ++
    List.range' 126 2 ++
    List.range' 128 2 ++
    List.range' 130 2 ++
    List.range' 132 2 ++
    List.range' 134 2 ++
    List.range' 136 2 ++
    List.range' 138 2 ++
    List.range' 140 2 ++
    List.range' 142 2 ++
    List.range' 144 2 ++
    List.range' 146 2 ++
    List.range' 148 2 ++
    List.range' 150 2 ++
    List.range' 152 2 ++
    List.range' 154 2 ++
    List.range' 156 2 ++
    List.range' 158 2 ++
    List.range' 160 2 ++
    List.range' 162 2 ++
    List.range' 164 2 ++
    List.range' 166 2 ++
    List.range' 168 2 ++
    List.range' 170 2 ++
    List.range' 172 2 ++
    List.range' 174 2 ++
    List.range' 176 2 ++
    List.range' 178 2 ++
    List.range' 180 2 ++
    List.range' 182 2 ++
    List.range' 184 2 ++
    List.range' 186 2 ++
    List.range' 188 2 ++
    List.range' 190 2 ++
    List.range' 192 2 ++
    List.range' 194 2 ++
    List.range' 196 2 ++
    List.range' 198 2 ++
    List.range' 200 2 ++
    List.range' 202 2 ++
    List.range' 204 2 ++
    List.range' 206 2 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    full_0, full_1, full_2, full_3, full_4, full_5, full_6, full_7,
    full_8, full_9, full_10, full_11, full_12, full_13, full_14, full_15,
    full_16, full_17, full_18, full_19, full_20, full_21, full_22, full_23,
    full_24, full_25, full_26, full_27, full_28, full_29, full_30, full_31,
    full_32, full_33, full_34, full_35, full_36, full_37, full_38, full_39,
    full_40, full_41, full_42, full_43, full_44, full_45, full_46, full_47,
    full_48, full_49, full_50, full_51, full_52, full_53, full_54, full_55,
    full_56, full_57, full_58, full_59, full_60, full_61, full_62, full_63,
    full_64, full_65, full_66, full_67, full_68, full_69, full_70, full_71,
    full_72, full_73, full_74, full_75, full_76, full_77, full_78, full_79,
    full_80, full_81, full_82, full_83, full_84, full_85, full_86, full_87,
    full_88, full_89, full_90, full_91, full_92, full_93, full_94, full_95,
    full_96, full_97, full_98, full_99, full_100, full_101, full_102, full_103, Bool.and_self]

end Classification.Decimal.Cell

open Classification.Decimal.Cell
theorem OMA.solution : OMA.R_oeis_a230107_R3_H1_R1.H3 := by
  unfold OMA.R_oeis_a230107_R3_H1_R1.H3
  rw [tableEq]
  have h := batch
  simp only [List.all_eq_true, List.mem_range] at h
  exact h
