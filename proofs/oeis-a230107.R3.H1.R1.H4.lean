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
theorem full_104 : (List.range' 208 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_105 : (List.range' 210 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_106 : (List.range' 212 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_107 : (List.range' 214 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_108 : (List.range' 216 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_109 : (List.range' 218 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_110 : (List.range' 220 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_111 : (List.range' 222 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_112 : (List.range' 224 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_113 : (List.range' 226 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_114 : (List.range' 228 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_115 : (List.range' 230 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_116 : (List.range' 232 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_117 : (List.range' 234 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_118 : (List.range' 236 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_119 : (List.range' 238 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_120 : (List.range' 240 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_121 : (List.range' 242 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_122 : (List.range' 244 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_123 : (List.range' 246 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_124 : (List.range' 248 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_125 : (List.range' 250 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_126 : (List.range' 252 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_127 : (List.range' 254 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_128 : (List.range' 256 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_129 : (List.range' 258 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_130 : (List.range' 260 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_131 : (List.range' 262 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_132 : (List.range' 264 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_133 : (List.range' 266 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_134 : (List.range' 268 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_135 : (List.range' 270 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_136 : (List.range' 272 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_137 : (List.range' 274 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_138 : (List.range' 276 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_139 : (List.range' 278 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_140 : (List.range' 280 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_141 : (List.range' 282 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_142 : (List.range' 284 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_143 : (List.range' 286 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_144 : (List.range' 288 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_145 : (List.range' 290 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_146 : (List.range' 292 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_147 : (List.range' 294 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_148 : (List.range' 296 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_149 : (List.range' 298 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_150 : (List.range' 300 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_151 : (List.range' 302 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_152 : (List.range' 304 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_153 : (List.range' 306 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_154 : (List.range' 308 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_155 : (List.range' 310 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_156 : (List.range' 312 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_157 : (List.range' 314 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_158 : (List.range' 316 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_159 : (List.range' 318 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_160 : (List.range' 320 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_161 : (List.range' 322 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_162 : (List.range' 324 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_163 : (List.range' 326 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_164 : (List.range' 328 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_165 : (List.range' 330 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_166 : (List.range' 332 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_167 : (List.range' 334 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_168 : (List.range' 336 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_169 : (List.range' 338 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_170 : (List.range' 340 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_171 : (List.range' 342 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_172 : (List.range' 344 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_173 : (List.range' 346 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_174 : (List.range' 348 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_175 : (List.range' 350 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_176 : (List.range' 352 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_177 : (List.range' 354 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_178 : (List.range' 356 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_179 : (List.range' 358 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_180 : (List.range' 360 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_181 : (List.range' 362 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_182 : (List.range' 364 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_183 : (List.range' 366 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_184 : (List.range' 368 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_185 : (List.range' 370 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_186 : (List.range' 372 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_187 : (List.range' 374 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_188 : (List.range' 376 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_189 : (List.range' 378 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_190 : (List.range' 380 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_191 : (List.range' 382 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_192 : (List.range' 384 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_193 : (List.range' 386 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_194 : (List.range' 388 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_195 : (List.range' 390 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_196 : (List.range' 392 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_197 : (List.range' 394 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_198 : (List.range' 396 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_199 : (List.range' 398 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_200 : (List.range' 400 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_201 : (List.range' 402 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_202 : (List.range' 404 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_203 : (List.range' 406 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_204 : (List.range' 408 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_205 : (List.range' 410 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_206 : (List.range' 412 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem full_207 : (List.range' 414 2).all fullCheck = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem batch : (List.range' 208 208).all fullCheck = true := by
  have e : List.range' 208 208 =
    List.range' 208 2 ++
    List.range' 210 2 ++
    List.range' 212 2 ++
    List.range' 214 2 ++
    List.range' 216 2 ++
    List.range' 218 2 ++
    List.range' 220 2 ++
    List.range' 222 2 ++
    List.range' 224 2 ++
    List.range' 226 2 ++
    List.range' 228 2 ++
    List.range' 230 2 ++
    List.range' 232 2 ++
    List.range' 234 2 ++
    List.range' 236 2 ++
    List.range' 238 2 ++
    List.range' 240 2 ++
    List.range' 242 2 ++
    List.range' 244 2 ++
    List.range' 246 2 ++
    List.range' 248 2 ++
    List.range' 250 2 ++
    List.range' 252 2 ++
    List.range' 254 2 ++
    List.range' 256 2 ++
    List.range' 258 2 ++
    List.range' 260 2 ++
    List.range' 262 2 ++
    List.range' 264 2 ++
    List.range' 266 2 ++
    List.range' 268 2 ++
    List.range' 270 2 ++
    List.range' 272 2 ++
    List.range' 274 2 ++
    List.range' 276 2 ++
    List.range' 278 2 ++
    List.range' 280 2 ++
    List.range' 282 2 ++
    List.range' 284 2 ++
    List.range' 286 2 ++
    List.range' 288 2 ++
    List.range' 290 2 ++
    List.range' 292 2 ++
    List.range' 294 2 ++
    List.range' 296 2 ++
    List.range' 298 2 ++
    List.range' 300 2 ++
    List.range' 302 2 ++
    List.range' 304 2 ++
    List.range' 306 2 ++
    List.range' 308 2 ++
    List.range' 310 2 ++
    List.range' 312 2 ++
    List.range' 314 2 ++
    List.range' 316 2 ++
    List.range' 318 2 ++
    List.range' 320 2 ++
    List.range' 322 2 ++
    List.range' 324 2 ++
    List.range' 326 2 ++
    List.range' 328 2 ++
    List.range' 330 2 ++
    List.range' 332 2 ++
    List.range' 334 2 ++
    List.range' 336 2 ++
    List.range' 338 2 ++
    List.range' 340 2 ++
    List.range' 342 2 ++
    List.range' 344 2 ++
    List.range' 346 2 ++
    List.range' 348 2 ++
    List.range' 350 2 ++
    List.range' 352 2 ++
    List.range' 354 2 ++
    List.range' 356 2 ++
    List.range' 358 2 ++
    List.range' 360 2 ++
    List.range' 362 2 ++
    List.range' 364 2 ++
    List.range' 366 2 ++
    List.range' 368 2 ++
    List.range' 370 2 ++
    List.range' 372 2 ++
    List.range' 374 2 ++
    List.range' 376 2 ++
    List.range' 378 2 ++
    List.range' 380 2 ++
    List.range' 382 2 ++
    List.range' 384 2 ++
    List.range' 386 2 ++
    List.range' 388 2 ++
    List.range' 390 2 ++
    List.range' 392 2 ++
    List.range' 394 2 ++
    List.range' 396 2 ++
    List.range' 398 2 ++
    List.range' 400 2 ++
    List.range' 402 2 ++
    List.range' 404 2 ++
    List.range' 406 2 ++
    List.range' 408 2 ++
    List.range' 410 2 ++
    List.range' 412 2 ++
    List.range' 414 2 := by decide +kernel
  rw [e]
  simp only [List.all_append,
    full_104, full_105, full_106, full_107, full_108, full_109, full_110, full_111,
    full_112, full_113, full_114, full_115, full_116, full_117, full_118, full_119,
    full_120, full_121, full_122, full_123, full_124, full_125, full_126, full_127,
    full_128, full_129, full_130, full_131, full_132, full_133, full_134, full_135,
    full_136, full_137, full_138, full_139, full_140, full_141, full_142, full_143,
    full_144, full_145, full_146, full_147, full_148, full_149, full_150, full_151,
    full_152, full_153, full_154, full_155, full_156, full_157, full_158, full_159,
    full_160, full_161, full_162, full_163, full_164, full_165, full_166, full_167,
    full_168, full_169, full_170, full_171, full_172, full_173, full_174, full_175,
    full_176, full_177, full_178, full_179, full_180, full_181, full_182, full_183,
    full_184, full_185, full_186, full_187, full_188, full_189, full_190, full_191,
    full_192, full_193, full_194, full_195, full_196, full_197, full_198, full_199,
    full_200, full_201, full_202, full_203, full_204, full_205, full_206, full_207, Bool.and_self]

end Classification.Decimal.Cell

open Classification.Decimal.Cell
theorem OMA.solution : OMA.R_oeis_a230107_R3_H1_R1.H4 := by
  unfold OMA.R_oeis_a230107_R3_H1_R1.H4
  rw [tableEq]
  have h := batch
  rw [List.all_eq_true] at h
  intro j lo hi
  apply h j
  exact List.mem_range'.mpr ⟨j-208, by omega, by rw [Nat.one_mul]; omega⟩
