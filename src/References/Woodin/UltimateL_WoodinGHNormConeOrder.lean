import UltimateL_WoodinGHNormPrewellorderNames
import UltimateL_WoodinGHNormDenseCompare
import UltimateL_WoodinGHNormSignedSeedNames

/-! The actual signed Wadge cone of B carries the *entire* strict Wadge
prewellorder up to rank(B)+1 already in its very first Jensen step. Its
ambient rank graph need not belong there. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 420000

private set_predicate ConeStrict / coneStrict_m (w R f g d X Y) in M using Z.1 :=
  ⟪GhNormDenseRed(w,R,f,g,d,X,Y) ∧ ¬GhNormDenseRed(w,R,f,g,d,Y,X)⟫

 theorem gh_norm_cone_initial_order {w R f g P S U : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ts : M.TransitiveSet S)
    (level : Jh_step_d S U) (rs : M.mem R S) (ps : M.mem P S) :
    ∃ T, M.mem T U ∧ ∀ X Y, M.mem X P → M.mem Y P →
      (Rd_entry_d X Y T ↔ WadgeStrict (D:=M) w R X Y) := by
  obtain ⟨d,dr,cmp⟩ := gh_norm_bounded_wadge_compare Z real idx
  obtain ⟨rud,sub,_⟩ := jh_step_spec_l K₁ level
  have ru := sub R rs
  have pu := sub P ps
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  have fu := sub f (ts R rs f ((real.2 f).mpr (fn0_function_l K idx.fst)))
  have gu := sub g (ts R rs g ((real.2 g).mpr (fn0_function_l K idx.snd)))
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ coneStrict_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ .conj (gh_norm_dense_red_delta ..) (.neg (gh_norm_dense_red_delta ..)) }
  let ρ : Env M 5 := ⟨fun k=>[w,R,f,g,d].get k,fun _=>R⟩
  obtain ⟨T,tu,law⟩ := gh_norm_successor_binary Z ts level pu pu φ ρ
    (Fin.cases wu (Fin.cases ru (Fin.cases fu (Fin.cases gu (Fin.cases (sub d (ts R rs d dr)) (fun i=>i.elim0))))))
  refine ⟨T,tu,fun x y xp yp=>?_⟩
  have read : Rd_entry_d x y T ↔ ConeStrict (M:=M) w R f g d x y := by
    rw [law x y xp yp]; simp only [φ,schema_eval]; apply coneStrict_sat_l <;> first | exact Z | exact Z.1
  exact read.trans (and_congr (cmp x y) (not_congr (cmp y x)))

 theorem gh_norm_cone_initial_ranking {w R I f g B P S U X γ W δ s : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (words : Fseq_space_d J w w I)
    (seed : Seed (M:=M) P R S) (cone : GhNormSeedDownset Z R I B P)
    (level : Jh_step_d S U) (ranked : RankedWadge (D:=M) w R X γ W)
    (rankB : Rd_entry_d B δ W) (next : M.SuccessorOf s δ) :
    ∃ T h, M.mem T U ∧ GhNormActualRanking Z P T h s := by
  have seedmem : M.mem P S ∧ M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact ⟨tc.1 p tc.2.1 P ((pair P).mpr (.inl rfl)),tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))⟩
  obtain ⟨T,tu,strict⟩ := gh_norm_cone_initial_order Z real idx seed.transitive level seedmem.2 seedmem.1
  obtain ⟨pow,og,rk,onto,cmp⟩ := ranked
  have F := fn0_function_l K rk
  obtain ⟨bx,dg⟩ := rk.bound_l rankB
  have od := og.mem dg
  have br := (pow B).mp bx
  have bp := (cone B).mpr ⟨br,(gh_signed_iff_either_reduces Z real words br (B:=B)).mpr (.inl (reduces_refl Z real))⟩
  obtainₛ (point) h,hf,hr := ⟪a ∈ P ↦ i ∈ s | rd_entry0_sat_l(a,i,W)⟫ using J
  case value =>
    intro a ap
    obtain ⟨ar,red⟩ := (cone a).mp ap
    have ax := (pow a).mpr ar
    obtain ⟨i,ig,ai⟩ := rk.2.1 a ax
    have le : M.mem i s := by
      rcases KP.ordinal_trichotomy_l K (og.mem ig) od with eq|lt|gt
      · exact (next i).mpr (.inr (fun x=>eq ▸ Iff.rfl))
      · exact (next i).mpr (.inl lt)
      · have lt := (cmp B bx a ax δ dg i ig rankB ai).mpr gt
        exact False.elim (gh_not_reverse_of_wadge_strict Z real words ar lt red)
    exact ⟨i,le,ai,fun q aq=>F.1.2 a i q ai aq⟩
  refine ⟨T,h,tu,⟨KP.successor_isOrdinal K od next,hf,?_,?_⟩⟩
  · intro i is'
    rcases (next i).mp is' with id'|eq
    · have ig := og.transitive δ dg i id'
      obtain ⟨a,ax,ai⟩ := onto i ig
      have ar := (pow a).mp ax
      have red := ((cmp a ax B bx i ig δ dg ai rankB).mpr id').1
      have ap := (cone a).mpr ⟨ar,(gh_signed_iff_either_reduces Z real words ar).mpr (.inl red)⟩
      exact ⟨a,ap,(hr a i).mpr ⟨ap,ai⟩⟩
    · have eq := Z.1.eq_of_same_members i δ eq
      exact ⟨B,bp,(hr B i).mpr ⟨bp,eq.symm ▸ rankB⟩⟩
  · intro a b i k ap bP ai bk
    have aw := ((hr a i).mp ai).2
    have bw := ((hr b k).mp bk).2
    exact (strict a b ap bP).trans (cmp a (F.input_mem_of_pairMember aw) b (F.input_mem_of_pairMember bw)
      i (F.output_mem_of_pairMember aw) k (F.output_mem_of_pairMember bw) aw bw)

#print axioms gh_norm_cone_initial_order
#print axioms gh_norm_cone_initial_ranking
end UltimateL.Intro.RankMarker
