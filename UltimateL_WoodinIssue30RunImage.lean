import UltimateL_WoodinIssue30SmallDiagram
/-!
# Issue 30: full-member absoluteness for finite computations

The target may have new reals. The run and output tests refer
only to one given oracle, old finite words and digits. The pointed
*condition* itself will be compared in a subsequent lemma.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Relative
variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)

theorem issue30_zero_image {a : M.Domain} :
    (∀ r, ¬ M.mem r a) ↔ (∀ t, ¬ N.mem t (k.map a)) := by
  constructor
  · intro empty t hit
    obtain ⟨r,ra,_⟩ := (k.full _ _).mp hit
    exact empty r ra
  · exact fun no r ra => no _ (k.mem.mpr ra)

include Z ZN in
theorem issue30_one_image {a : M.Domain} :
    M.IsOrdinalOne a ↔ N.IsOrdinalOne (k.map a) := by
  have push {b} (one : M.IsOrdinalOne b) : N.IsOrdinalOne (k.map b) := by
    obtain ⟨c,empty,su⟩ := one
    exact ⟨k.map c,(issue30_zero_image k).mp empty,
      image_successor_l k.map k.inj k.full (hEN:=ZN.1) Z.1 su⟩
  refine ⟨push,?_⟩
  intro one
  obtain ⟨b,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  obtain ⟨c,su⟩ := KP.exists_successor (ZF.modelsKP Z) b
  have yes : M.IsOrdinalOne c := ⟨b,empty,su⟩
  exact k.inj (Structure.IsOrdinalOne.eq ZN.1 (push yes) one) ▸ yes

include Z ZN in
theorem issue30_bit_image {i z : M.Domain} :
    Issue30Bit (M:=M) i z ↔ Issue30Bit (M:=N) (k.map i) (k.map z) := by
  constructor
  · rintro ⟨a,one,edge⟩
    exact ⟨k.map a,(issue30_one_image Z ZN k).mp one,
      (image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp edge⟩
  · rintro ⟨a,one,edge⟩
    obtain ⟨d,b,db,eq,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full edge
    exact ⟨b,(issue30_one_image Z ZN k).mpr one,k.inj eq ▸ db⟩

theorem issue30_comp_image {t s : M.Domain} :
    Issue30Comp (M:=M) t s ↔ Issue30Comp (M:=N) (k.map t) (k.map s) :=
  or_congr (image_subset_iff_l k.map k.inj k.full).symm
    (image_subset_iff_l k.map k.inj k.full).symm

theorem issue30_branch_image {L p h : M.Domain} :
    Branch_d L p h ↔ Branch_d (k.map L) (k.map p) (k.map h) := by
  constructor
  · intro br t tl th
    obtain ⟨s,sl,rfl⟩ := (k.full _ _).mp tl
    exact k.mem.mpr (br s sl ((image_subset_iff_l k.map k.inj k.full).mp th))
  · exact fun br s sl sh => k.mem.mp (br _ (k.mem.mpr sl)
      ((image_subset_iff_l k.map k.inj k.full).mpr sh))

variable {w L : M.Domain} (hw : M.IsOmega w) (sp : Fseq_space_d I w w L) (ψ : Rt_form_m 4)
local_alias "τ" => issue30FiniteSchema ψ
include hw sp ZN

theorem issue30_run_image {h e a b : M.Domain} :
    Issue30Run τ L h e a b ↔
      Issue30Run τ (k.map L) (k.map h) (k.map e) (k.map a) (k.map b) := by
  constructor
  · rintro ⟨t,tl,th,hit⟩
    exact ⟨k.map t,k.mem.mpr tl,(image_subset_iff_l k.map k.inj k.full).mpr th,
      (issue30_run_absolute Z ZN k hw sp ψ e a t b).mp hit⟩
  · rintro ⟨s,sl,sh,hit⟩
    obtain ⟨t,tl,rfl⟩ := (k.full _ _).mp sl
    exact ⟨t,tl,(image_subset_iff_l k.map k.inj k.full).mp sh,
      (issue30_run_absolute Z ZN k hw sp ψ e a t b).mpr hit⟩

theorem issue30_output_image {h e y : M.Domain} :
    Issue30Output Z τ w L h e y ↔
      Issue30Output ZN τ (k.map w) (k.map L) (k.map h) (k.map e) (k.map y) := by
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  constructor
  · rintro ⟨ew,fy,result⟩
    refine ⟨k.mem.mpr ew,image_function_l k.map k.inj k.full fy,?_⟩
    intro i iw b bw
    obtain ⟨s,sw,rfl⟩ := (k.full _ _).mp iw
    obtain ⟨t,tw,rfl⟩ := (k.full _ _).mp bw
    exact (edge _ _ _).symm.trans ((result s sw t tw).trans (issue30_run_image Z ZN k hw sp ψ))
  · rintro ⟨ew,fy,result⟩
    exact ⟨k.mem.mp ew,issue30_function_pull Z ZN k fy,fun i iw b bw =>
      (edge _ _ _).trans ((result _ (k.mem.mpr iw) _ (k.mem.mpr bw)).trans
        (issue30_run_image Z ZN k hw sp ψ).symm)⟩

#print axioms issue30_bit_image
#print axioms issue30_output_image
end UltimateL.Intro.WeakCollapse
