import UltimateL_WoodinIssue30Reseparate
/-!
# Issue 30: move observations and full positions without identifying powersets

The comparison acts on old real parameters and corresponding labels
at one position. It allows different formulas on the two sides.
Both directions of address agreement are verified on the actual
finite-word computation language.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Relative
variable {B N : Structure.{0}}

structure Issue30Paired (d : FullMap M N) (e : FullMap B N)
    (m n : UnarySchema 3) (addr : UnarySchema 2)
    (w S H ξ R : M.Domain) (v T G η Q : B.Domain) : Prop where
  hw : M.IsOmega w
  hv : B.IsOmega v
  numbers : d.map w = e.map v
  old : d.map R = e.map Q
  labels : ∃ a b, d.map a = e.map b ∧
    (∀ x, Issue30Label m S H ξ x ↔ x = a) ∧ (∀ y, Issue30Label n T G η y ↔ y = b)
  addrMatch : ∀ i j x y, d.map i = e.map j → d.map x = e.map y →
    (Issue30Addr addr H i x ↔ Issue30Addr addr G j y)

variable (ZB : B.Models ZF) (ZN : N.Models ZF)
  {d : FullMap M N} {e : FullMap B N} {m n : UnarySchema 3} {addr : UnarySchema 2}
  {w S H ξ R : M.Domain} {v T G η Q : B.Domain}
  (pair : Issue30Paired d e m n addr w S H ξ R v T G η Q)
include pair

theorem issue30_paired_reverse :
    Issue30Paired e d n m addr v T G η Q w S H ξ R := by
  obtain ⟨a,b,eq,la,lb⟩ := pair.labels
  exact ⟨pair.hv,pair.hw,pair.numbers.symm,pair.old.symm,⟨b,a,eq.symm,lb,la⟩,
    fun j i y x ji yx => (pair.addrMatch i j x y ji.symm yx.symm).symm⟩

include Z ZB ZN in
theorem issue30_paired_obs {A x : M.Domain} {y : B.Domain}
    (pos : Issue30Position m addr S H R ξ A)
    (yr : B.mem y Q) (xy : d.map x = e.map y) :
    Issue30Obs n addr T G v η y ↔ M.mem x A := by
  have xr := d.mem.mp (show N.mem (d.map x) (d.map R) by rw [xy,pair.old]; exact e.mem.mpr yr)
  obtain ⟨_,_,u,hu,total,correct⟩ := pos
  obtain rfl := pair.hw.eq_l Z.1 hu
  obtain ⟨a,b,ab,la,lb⟩ := pair.labels
  have bits {i j} (ij : d.map i = e.map j) : Issue30Bit (M:=M) i a ↔ Issue30Bit (M:=B) j b := by
    apply (issue30_bit_image Z ZN d).trans
    rw [ab,ij]
    exact (issue30_bit_image ZB ZN e).symm
  constructor
  · rintro ⟨t,ht,j,jv,read,bit⟩
    obtain rfl := (lb t).mp ht
    have ew := e.mem.mpr jv
    rw [← pair.numbers] at ew
    obtain ⟨i,iw,ij⟩ := (d.full _ _).mp ew
    exact (correct _ ((la _).mpr rfl) i iw x xr ((pair.addrMatch i j x y ij xy).mpr read)).mp
      ((bits ij).mpr bit)
  · intro xa
    obtain ⟨i,iw,read⟩ := total x xr
    have ev := d.mem.mpr iw
    rw [pair.numbers] at ev
    obtain ⟨j,jv,ji⟩ := (e.full _ _).mp ev
    exact ⟨b,(lb _).mpr rfl,j,jv,(pair.addrMatch i j x y ji.symm xy).mp read,
      (bits ji.symm).mp ((correct _ ((la _).mpr rfl) i iw x xr read).mpr xa)⟩

include Z ZB ZN in
theorem issue30_paired_position {A : M.Domain} {D : B.Domain}
    (pos : Issue30Position m addr S H R ξ A)
    (same : d.map A = e.map D) : Issue30Position n addr T G Q η D := by
  obtain ⟨sub,_,u,hu,total,correct⟩ := pos
  obtain rfl := pair.hw.eq_l Z.1 hu
  obtain ⟨a,b,ab,la,lb⟩ := pair.labels
  refine ⟨?_,⟨b,(lb _).mpr rfl⟩,v,pair.hv,?_,?_⟩
  · apply (image_subset_iff_l e.map e.inj e.full).mp
    rw [← same,← pair.old]
    exact (image_subset_iff_l d.map d.inj d.full).mpr sub
  · intro y yq
    have ey := e.mem.mpr yq
    rw [← pair.old] at ey
    obtain ⟨x,xr,xy⟩ := (d.full _ _).mp ey
    obtain ⟨i,iw,read⟩ := total x xr
    have ev := d.mem.mpr iw
    rw [pair.numbers] at ev
    obtain ⟨j,jv,ji⟩ := (e.full _ _).mp ev
    exact ⟨j,jv,(pair.addrMatch i j x y ji.symm xy).mp read⟩
  · intro t ht j jv y yq read
    obtain rfl := (lb t).mp ht
    have ey := e.mem.mpr yq
    have ej := e.mem.mpr jv
    rw [← pair.old] at ey
    rw [← pair.numbers] at ej
    obtain ⟨x,xr,xy⟩ := (d.full _ _).mp ey
    obtain ⟨i,iw,ij⟩ := (d.full _ _).mp ej
    apply (issue30_bit_image ZB ZN e).trans
    apply Iff.trans _ e.mem
    rw [← ab,← ij,← same,← xy]
    exact (issue30_bit_image Z ZN d).symm.trans
      ((correct a ((la a).mpr rfl) i iw x xr ((pair.addrMatch _ _ _ _ ij xy).mpr read)).trans d.mem.symm)

#print axioms issue30_paired_obs
#print axioms issue30_paired_position
end UltimateL.Intro.WeakCollapse
