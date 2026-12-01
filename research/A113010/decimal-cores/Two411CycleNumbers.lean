import FiveCycleSum
import Two411

/-! One period and the remaining partial period for the eighth layer. -/
namespace A113010Gap.Two411.FiveOrbit
open FiveCycle

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 6000

def modulus : ℕ := 390625
def halfMod : ℕ := 195313
def weightStep : ℕ := 24776680880121
def initialPhase : ℕ := 370111
def initialWeight : ℕ := 20480503304229
def period : ℕ := 312500
def span : ℕ := (coreLength-1024)-4096
def fullCycles : ℕ := span/period

private abbrev AtColumn (n total : ℕ) := series factor modulus halfMod weightStep initialPhase initialWeight n = (total:ZMod factor)

private def startAt (q v r i : ℕ) := r*Certificate.powerMod v q 19 i % q

private theorem startAt_cast {q v r i : ℕ} (hi : i<2^19) : (startAt q v r i:ZMod q)=r*(v:ZMod q)^i := by
  rw [startAt,ZMod.natCast_mod,Nat.cast_mul,Certificate.powerMod_eq _ _ _ _ hi,ZMod.natCast_mod,Nat.cast_pow]

private theorem add_chunk {i k n before after : ℕ} (old : AtColumn i before) (hlen : i+k=n)
    (hi : i<2^19) (hk : k≤2^13)
    (value : (before+block factor modulus halfMod weightStep 13 k
      (startAt modulus halfMod initialPhase i) (startAt factor weightStep initialWeight i))%factor=after) :
    AtColumn n after := by
  unfold AtColumn at old ⊢
  have hr : startAt modulus halfMod initialPhase i < modulus := Nat.mod_lt _ (by decide)
  rw [← hlen,series_add (startAt_cast hi) (startAt_cast hi),old,← block_spec 13 k _ _ hr hk]
  have h := congrArg (fun z : ℕ => (z:ZMod factor)) value
  simpa only [ZMod.natCast_mod,Nat.cast_add] using h

private theorem part0 : AtColumn 0 0 := by simp [AtColumn,series]
local macro "checked_chunk " k:num " from " prev:ident : term =>
  `(add_chunk (k:=$k) $prev (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/- Successive bounded certificates, sharing the prefix at 235817. -/
private theorem part1 : AtColumn 8192 672079774519 := checked_chunk 8192 from part0
private theorem part2 : AtColumn 16384 16453977892953 := checked_chunk 8192 from part1
private theorem part3 : AtColumn 24576 20801529161824 := checked_chunk 8192 from part2
private theorem part4 : AtColumn 32768 14566051141453 := checked_chunk 8192 from part3
private theorem part5 : AtColumn 40960 25711704641061 := checked_chunk 8192 from part4
private theorem part6 : AtColumn 49152 24293382391496 := checked_chunk 8192 from part5
private theorem part7 : AtColumn 57344 26445074830353 := checked_chunk 8192 from part6
private theorem part8 : AtColumn 65536 21510386037304 := checked_chunk 8192 from part7
private theorem part9 : AtColumn 73728 16273393017574 := checked_chunk 8192 from part8
private theorem part10 : AtColumn 81920 6337385694969 := checked_chunk 8192 from part9
private theorem part11 : AtColumn 90112 2678594658864 := checked_chunk 8192 from part10
private theorem part12 : AtColumn 98304 28367311786740 := checked_chunk 8192 from part11
private theorem part13 : AtColumn 106496 4393762134847 := checked_chunk 8192 from part12
private theorem part14 : AtColumn 114688 28084108345706 := checked_chunk 8192 from part13
private theorem part15 : AtColumn 122880 14916365986455 := checked_chunk 8192 from part14
private theorem part16 : AtColumn 131072 1634009896761 := checked_chunk 8192 from part15
private theorem part17 : AtColumn 139264 4746200304332 := checked_chunk 8192 from part16
private theorem part18 : AtColumn 147456 29027616537274 := checked_chunk 8192 from part17
private theorem part19 : AtColumn 155648 13696380364500 := checked_chunk 8192 from part18
private theorem part20 : AtColumn 163840 30727744592645 := checked_chunk 8192 from part19
private theorem part21 : AtColumn 172032 27478108089316 := checked_chunk 8192 from part20
private theorem part22 : AtColumn 180224 21368321896030 := checked_chunk 8192 from part21
private theorem part23 : AtColumn 188416 24495266863703 := checked_chunk 8192 from part22
private theorem part24 : AtColumn 196608 16047661393380 := checked_chunk 8192 from part23
private theorem part25 : AtColumn 204800 26213845425138 := checked_chunk 8192 from part24
private theorem part26 : AtColumn 212992 28487894058624 := checked_chunk 8192 from part25
private theorem part27 : AtColumn 221184 27116593964515 := checked_chunk 8192 from part26
private theorem part28 : AtColumn 229376 8729821298294 := checked_chunk 8192 from part27
private theorem part29 : AtColumn 235817 28589562691832 := checked_chunk 6441 from part28
private theorem part30 : AtColumn 244009 14828048876502 := checked_chunk 8192 from part29
private theorem part31 : AtColumn 252201 21245964393152 := checked_chunk 8192 from part30
private theorem part32 : AtColumn 260393 17099418335312 := checked_chunk 8192 from part31
private theorem part33 : AtColumn 268585 12464336031185 := checked_chunk 8192 from part32
private theorem part34 : AtColumn 276777 21048678821122 := checked_chunk 8192 from part33
private theorem part35 : AtColumn 284969 14613679509072 := checked_chunk 8192 from part34
private theorem part36 : AtColumn 293161 924961946374 := checked_chunk 8192 from part35
private theorem part37 : AtColumn 301353 22251732642577 := checked_chunk 8192 from part36
private theorem part38 : AtColumn 309545 5779905584285 := checked_chunk 8192 from part37
private theorem part39 : AtColumn 312500 27378836358288 := checked_chunk 2955 from part38

theorem period_block : series factor modulus halfMod weightStep initialPhase initialWeight period
    = 27378836358288 := part39

theorem end_block : series factor modulus halfMod weightStep initialPhase initialWeight 235817
    = 28589562691832 := part29

private theorem cert {p b e d z : ℕ} (he : e<2^d) (hc : Certificate.powerMod b p d e=z) :
    (b:ZMod p)^e=(z:ZMod p) := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod (b^e) p, ← Certificate.powerMod_eq b p d e he,hc]

private theorem solve {x t g a b ans inv : ZMod factor} (h : (t-1)*x=(g-1)*a+(t-1)*g*b)
    (hi : inv*(t-1)=1) (hz : inv*((g-1)*a+(t-1)*g*b)=ans) : x=ans := by
  rw [← h,← mul_assoc,hi,one_mul] at hz
  exact hz

theorem total_series : series factor modulus halfMod weightStep initialPhase initialWeight span =
    24290874223849 := by
  have hv : (halfMod:ZMod modulus)^period=1 :=
    cert (b:=halfMod) (p:=modulus) (e:=period) (d:=19) (z:=1) (by decide +kernel) (by decide +kernel)
  have ht : (weightStep:ZMod factor)^period=20313579062883 :=
    cert (b:=weightStep) (p:=factor) (e:=period) (d:=19) (z:=20313579062883)
      (by decide +kernel) (by decide +kernel)
  have hg : (20313579062883:ZMod factor)^fullCycles=12075037635510 :=
    cert (b:=20313579062883) (p:=factor) (e:=fullCycles) (d:=1358) (z:=12075037635510)
      (by decide +kernel) (by decide +kernel)
  have h := cycles (p:=factor) (q:=modulus) (v:=halfMod) (W:=weightStep) (T:=period)
    hv initialPhase initialWeight fullCycles 235817
  dsimp only at h
  rw [show period*fullCycles+235817=span by decide +kernel,ht,hg,period_block,end_block] at h
  exact solve (inv:=19654886422719) h (by decide +kernel) (by decide +kernel)

end A113010Gap.Two411.FiveOrbit
