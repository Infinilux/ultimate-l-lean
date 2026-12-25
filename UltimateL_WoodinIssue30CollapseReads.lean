import UltimateL_WoodinIssue30RankDigit
/-!
# Issue 30: a label at ξ is recovered at the same place in each common collapse

Only ξ+1 is collapsed. S need not be small or real-coded.
The filter in the lower model is the actual pullback of the
upper filter. All checks commute, including S, h and ξ.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
  {w L S h ξ δ P R : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
  (typed : Issue30Typed Z w S) (closed : Issue30Closed (M:=M) w S)
  (safe : Issue30Fence (M:=M) w S L) (fh : Structure.IsSetFunctionFromTo I h w w)
  (ox : M.IsOrdinal ξ) (su : M.SuccessorOf δ ξ)
  (seq : Fseq_space_d I w δ P) (O : Cond_order_d M P R P)
  (ord : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p)
  {y : N.Domain} (upper : Issue30AtRank ZN (k.map w) (k.map S) (k.map h) (k.map ξ) y)
include hw space typed closed safe fh ox su seq O ord upper

set_option maxHeartbeats 2400000 in
theorem issue30_collapse_reads {G : N.Domain → Prop}
    (gen : Generic_d N (k.map P) (k.map R) (k.map P) G) :
    let K := G ∘ k.map
    let W := extension_l M Z P R P K
    let low := gen.ground_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full
    let ZW := preserves_zf_l O Z low
    ∃ e : FullMap M W, (∀ d, Gval_d M P R P K d (e.map d)) ∧ ∃ z,
      Issue30AtRank ZW (e.map w) (e.map S) (e.map h) (e.map ξ) z ∧
      ∀ d i, Entry_d W (e.map d) (e.map i) z ↔ Entry_d N (k.map d) (k.map i) y := by
  intro K W low ZW
  let E := extension_l N ZN (k.map P) (k.map R) (k.map P) G
  have high := image_cond_order_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full O
  have ZE := preserves_zf_l high ZN gen
  obtain ⟨p,gp⟩ := low.inhabited
  obtain ⟨e,checks,ef,ei⟩ := check_map_l O Z low gp
  let l : FullMap M W := ⟨e,ei,ef⟩
  have eg a := (gval_check_map_l O Z low gp e checks a (e a)).mpr rfl
  obtain ⟨u,up,uf,ui⟩ := check_map_l high ZN gen (b:=k.map p) gp
  obtain ⟨j,_,push⟩ := issue30_same_square Z ZN k O gen
  have sq a : j.map (e a) = u (k.map a) :=
    ((gval_check_map_l high ZN gen (b:=k.map p) gp u up _ _).mp (push a _ (eg a))).symm
  have kw := image_omega_kp_l e ei ef Z (ZF.modelsKP ZW) hw
  have ks := image_fseq_l Z ZW e ei ef hw kw space
  have kh := image_function_l (hEN:=ZW.1) (hPN:=KP.exists_pair (ZF.modelsKP ZW)) e ei ef fh
  have ko := image_ordinal_l e ei ef Z.1 (fun _ ne => KP.mem_minimal_exists_d (ZF.modelsKP ZW) ne) ox
  have ku := image_successor_l e ei ef (hEN:=ZW.1) Z.1 su
  obtain ⟨g,fg,onto,_⟩ := fseq_generic_surjection_l Z hw seq ord low O
    ⟨ξ,su.predecessor_mem⟩ gp e ei ef checks
  have small := issue30_least_occurrence ZW kw fg onto
  have mapped : Issue30AtRank ZE (j.map (e w)) (j.map (e S)) (j.map (e h)) (j.map (e ξ)) (u y) := by
    rw [sq,sq,sq,sq]
    have hh := image_function_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN)) k.map k.inj k.full fh
    exact issue30_rank_image ZN ZE ⟨u,ui,uf⟩ hh.1 upper
  obtain ⟨z,hit⟩ := issue30_countable_rank_down ZW ZE j kw ks
    (ZFC.dc_l _ (preserves_zfc_l O C low) kw) (issue30_typed_image Z ZW l typed)
    (issue30_closed_image Z ZW l closed) kh ko ku small mapped
  have jw := image_omega_kp_l j.map j.inj j.full ZW (ZF.modelsKP ZE) kw
  have js := image_fseq_l ZW ZE j.map j.inj j.full kw jw ks
  have jh := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) j.map j.inj j.full kh
  have eq : j.map z = u y := issue30_rank_unique ZE jw js jh
    (issue30_fence_image ZW ZE j (issue30_fence_image Z ZW l safe))
    (issue30_rank_image ZW ZE j kh.1 hit) mapped
  refine ⟨l,eg,z,hit,?_⟩
  intro d i
  change Entry_d W (e d) (e i) z ↔ _
  apply (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP ZW)) ZE.1 _ _ _).trans
  rw [sq,sq,eq]
  exact (image_entry_iff_l u ui uf (KP.exists_pair (ZF.modelsKP ZN)) ZE.1 _ _ _).symm

#print axioms issue30_collapse_reads
end UltimateL.Intro.WeakCollapse
