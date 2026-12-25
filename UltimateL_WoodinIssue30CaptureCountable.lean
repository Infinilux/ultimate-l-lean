import UltimateL_WoodinIssue30CollapseReads
/-!
# Issue 30: coded-label capture in a countable upper structure

No pair of mutually generic filters is needed. For each proposed
digit, a fresh upper generic through the actual witnessing condition
recovers exactly the same prescribed upper digit. The entire readout
is then collected by one ground Separation.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


section
variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
  (count : ∃ e : Nat → N.Domain, Function.Surjective e)
  {w L S h ξ δ P R : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
  (typed : Issue30Typed Z w S) (closed : Issue30Closed (M:=M) w S)
  (safe : Issue30Fence (M:=M) w S L) (fh : Structure.IsSetFunctionFromTo I h w w)
  (ox : M.IsOrdinal ξ) (su : M.SuccessorOf δ ξ)
  (seq : Fseq_space_d I w δ P) (O : Cond_order_d M P R P)
  (ord : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p)
  {y : N.Domain} (upper : Issue30AtRank ZN (k.map w) (k.map S) (k.map h) (k.map ξ) y)
include count hw space typed closed safe fh ox upper

include su seq O ord in
set_option maxHeartbeats 1300000 in
theorem issue30_possible_digit_iff (d i : M.Domain) :
    Issue30CanDigit (M:=M) P R w S h ξ d i ↔ Entry_d N (k.map d) (k.map i) y := by
  obtain ⟨v,onto⟩ := count
  have high := image_cond_order_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full O
  have run := @issue30_collapse_reads M C N ZN k w L S h ξ δ P R hw space
    typed closed safe fh ox su seq O ord y upper
  constructor
  · intro can
    obtain ⟨r,rp,atR⟩ := issue30_digit_witness Z O can
    obtain ⟨G,gen,gr⟩ := internal_generic_l high v onto (k.mem.mpr rp)
      (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (k.inj eq ▸ rp))
    have low := gen.ground_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full
    obtain ⟨e,eg,z,hit,law⟩ := run gen
    obtain ⟨z',hit',di⟩ := atR _ low gr e.map eg
    have ZW := preserves_zf_l O Z low
    have ew := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZW) hw
    have es := image_fseq_l Z ZW e.map e.inj e.full hw ew space
    have eh := image_function_l (hEN:=ZW.1) (hPN:=KP.exists_pair (ZF.modelsKP ZW))
      e.map e.inj e.full fh
    obtain rfl := issue30_rank_unique ZW ew es eh (issue30_fence_image Z ZW e safe) hit hit'
    exact (law d i).mp di
  · intro di
    obtainₛ b, empty := ⟪∅[M]⟫
    have bw := num_mem_l Z.1 hw (show Num_d 0 b from empty)
    have bp := (seq b).mpr ⟨b,bw,ds_empty_fun_l I empty⟩
    obtain ⟨G,gen,_⟩ := internal_generic_l high v onto (k.mem.mpr bp)
      (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (k.inj eq ▸ bp))
    have low := gen.ground_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full
    obtain ⟨e,eg,z,hit,law⟩ := run gen
    exact issue30_digit_possible Z O low e.map eg ⟨z,hit,(law d i).mpr di⟩

theorem issue30_label_capture_countable : ∃ z, Structure.IsSetFunctionFromTo I z w w ∧ k.map z = y := by
  obtain ⟨δ,_,suc⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ox
  obtain ⟨B,V,sp,O',read⟩ := fseq_collapse_order_l Z hw δ
  have eq := issue30_possible_digit_iff C ZN k count hw space typed closed safe fh ox suc sp O' read upper
  have fy := issue30_rank_real ZN upper
  obtainₛ (point) z, fn, law := ⟪d ∈ w ↦ i ∈ w | Issue30CanDigit(B,V,w,S,h,ξ,d,i)⟫ using I
  case value =>
    intro d dw
    obtain ⟨j,jw,dj⟩ := fy.2.2 (k.map d) (k.mem.mpr dw)
    obtain ⟨i,iw,rfl⟩ := (k.full w _).mp jw
    exact ⟨i,iw,(eq _ _).mpr dj,fun l hit => k.inj (fy.1.2 _ _ _ dj ((eq d l).mp hit))⟩
  refine ⟨z,fn,?_⟩
  have uk := image_function_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN))
    k.map k.inj k.full fn
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  apply Structure.IsSetRelation.eq_of_pairMember_iff ZN.1 uk.1.1 fy.1.1
  intro x b
  constructor
  · intro xb
    obtain ⟨d,i,di,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full xb
    exact (eq d i).mp (((law _ _).mp di).2)
  · intro xb
    obtain ⟨d,dw,rfl⟩ := (k.full _ _).mp (fy.input_mem_of_pairMember xb)
    obtain ⟨i,_,rfl⟩ := (k.full _ _).mp (fy.output_mem_of_pairMember xb)
    exact (edge _ _ _).mp ((law d i).mpr ⟨dw,(eq _ _).mpr xb⟩)
end

#print axioms issue30_possible_digit_iff
#print axioms issue30_label_capture_countable
end UltimateL.Intro.WeakCollapse
