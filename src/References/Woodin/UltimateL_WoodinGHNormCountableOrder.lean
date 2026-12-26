import UltimateL_WoodinGHNormPrewellorderNames

/-! Every ambient countable nonzero ordinal has a genuine early
natural-number prewellorder. The arbitrarily high rank map is *not*
assumed in the Jensen level: only the real code of its binary relation
is read in J₁(S), then the rank prefixes reconstruct it. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 550000

 theorem gh_norm_omega_internal_names {w R V U : M.Domain} (real : Baire_d J w R)
    (tv : M.TransitiveSet V) (level : Jh_step_d V U) (ru : M.mem R U) :
    M.mem w U ∧ ∃ H, M.mem H U ∧ GhNormPartialNames (M:=M) R w H := by
  have rud := (jh_step_spec_l K₁ level).1
  have tr := jh_step_transitive_l K₁ tv level
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨e,_,ew⟩ := real.1.1.1
  let φ : Delta0BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 2) .newest (.bound 1)
                                    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _=>e,fun _=>e⟩
  obtain ⟨H,hu,hh⟩ := gh_norm_successor_binary Z tv level ru wu φ ρ (fun _=>tr w wu e ew)
  have read {x i} (xr : M.mem x R) (iw : M.mem i w) : Rd_entry_d x i H ↔ Rd_entry_d e i x := by
    rw [hh x i xr iw];simp only [φ,schema_eval,rd_entry0_sat_l Z.1];rfl
  refine ⟨wu,H,hu,?_,fun r rr i iw j jw ri rj=>(gh_norm_obj_eq Z).mpr
    (((real.2 r).mp rr).1.2 e i j ((read rr iw).mp ri) ((read rr jw).mp rj))⟩
  intro i iw
  obtain ⟨x,xf,h⟩ := fn0_constant_l K (A:=w) iw
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  exact ⟨x,xr,(read xr iw).mpr ((h e i).mpr ⟨ew,rfl⟩)⟩

 theorem gh_norm_countable_ordinal_early_order {w R S V f g α : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ts : M.TransitiveSet S)
    (level : Jh_step_d S V) (rs : M.mem R S) (oa : M.IsOrdinal α) (ne : ∃i, M.mem i α)
    (count : M.CardinalLessOrEqual J α w) :
    ∃ T h, M.mem T V ∧ GhNormActualRanking Z w T h α := by
  obtain ⟨k,fn,inject⟩ := count
  obtain ⟨a0,a0a⟩ := ne
  obtainₛ (point) h,hf,read := ⟪i ∈ w ↦ a ∈ α | rd_entry0_sat_l(a,i,k) ∨
    (a=a0 ∧ ¬ ∃ x ∈ α, rd_entry0_sat_l(x,i,k))⟫ using J
  case value =>
    intro i _
    by_cases has : ∃ a, M.mem a α ∧ Rd_entry_d a i k
    · obtain ⟨a,aa,ai⟩ := has
      refine ⟨a,aa,Or.inl ai,?_⟩
      rintro y (yi|⟨_,no⟩)
      · exact inject a y i ai yi
      · exact False.elim (no ⟨a,aa,ai⟩)
    · exact ⟨a0,a0a,Or.inr ⟨rfl,has⟩,fun y yy=>yy.elim
        (fun yi=>False.elim (has ⟨y,fn.input_mem_of_pairMember yi,yi⟩)) (fun h=>h.1.symm)⟩
  have onto : M.IsSetSurjectiveOnto J h w α := by
    intro a aa
    obtain ⟨i,iw,ai⟩ := fn.2.2 a aa
    exact ⟨i,iw,(read i a).mpr ⟨iw,Or.inl ai⟩⟩
  obtainₛ O,rel,how := ⟪i,j ∈ w | ∃ a ∈ α, ∃ b ∈ α, rd_entry0_sat_l(i,a,h) ∧ rd_entry0_sat_l(j,b,h) ∧ a ∈ b⟫ using J
  obtain ⟨c,bin,code,_⟩ := bc_edges_encode_l Z real.1 rel
  have cr := (real.2 c).mpr (fn0_function_l K bin.1)
  obtain ⟨rud,sub,_⟩ := jh_step_spec_l K₁ level
  obtain ⟨_,_,wv,_⟩ := gh_rud_closed_real_core Z real rud (sub R rs)
  have fu := sub f (ts R rs f ((real.2 f).mpr (fn0_function_l K idx.fst)))
  have gu := sub g (ts R rs g ((real.2 g).mpr (fn0_function_l K idx.snd)))
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ[kc_bit_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl] kc_bit_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ kc_bit_delta_l .. }
  let ρ : Env M 3 := ⟨fun i=>[f,g,c].get i,fun _=>c⟩
  obtain ⟨T,tv,test⟩ := gh_norm_successor_binary Z ts level wv wv φ ρ
    (Fin.cases fu (Fin.cases gu (Fin.cases (sub c (ts R rs c cr)) (fun i=>i.elim0))))
  refine ⟨T,h,tv,⟨oa,hf,onto,?_⟩⟩
  intro i j a b iw jw ia jb
  have bits : Rd_entry_d i j T ↔ Kc_bit_d (M:=M) f g c i j := by
    rw [test i j iw jw];simp only [φ,schema_eval];apply kc_bit_sat_l;exact Z.1
  apply (bits.trans ((kc_bit_read_l idx bin.1 code i j).trans (how i j))).trans
  constructor
  · rintro ⟨_,_,x,_,y,_,ix,jy,xy⟩
    exact hf.1.2 i x a ix ia ▸ hf.1.2 j y b jy jb ▸ xy
  · exact fun ab=>⟨iw,jw,a,hf.output_mem_of_pairMember ia,b,hf.output_mem_of_pairMember jb,ia,jb,ab⟩

 theorem gh_norm_countable_index_internal {w R S f g α β V U : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ts : M.TransitiveSet S)
    (rs : M.mem R S) (v : Ja_d S α V) (next : M.SuccessorOf β α) (us : Relative.Ja_value_d S β U)
    (ne : ∃ i, M.mem i α) (count : M.CardinalLessOrEqual J α w) :
    ∃ H, M.mem H U ∧ GhNormPartialNames (M:=M) R α H := by
  obtain ⟨B,first⟩ := jh_step_exists_l K₁ S
  obtain ⟨T,h,tb,rank⟩ := gh_norm_countable_ordinal_early_order Z real idx ts first rs v.1 ne count
  have rb := (jh_step_spec_l K₁ first).2.1 R rs
  obtain ⟨wb,H,hb,nh⟩ := gh_norm_omega_internal_names Z real ts first rb
  have lift := gh_norm_first_step_subset Z first v.1 next us
  exact gh_norm_prewellorder_names Z rank ts first wb tb v (fun _=>id) next us (lift R rb) (lift H hb) nh

#print axioms gh_norm_omega_internal_names
#print axioms gh_norm_countable_ordinal_early_order
#print axioms gh_norm_countable_index_internal
end UltimateL.Intro.RankMarker
