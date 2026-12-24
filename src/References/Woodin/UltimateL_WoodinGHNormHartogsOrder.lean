import UltimateL_WoodinGHNormCountableOrdinalCodes
import UltimateL_WoodinGHNormSelectedEarlyBound
import UltimateL_WoodinGHTemplateDerivation

/-! The first uncountable ordinal *itself*, not just each countable
initial segment, is the length of a single prewellorder available in the
first Jensen layer. Its strict comparison uses the actual HC membership
interpreter on the original real codes. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 900000

private noncomputable def tripleRead {n} (φ : Rt_form_m 3) (A R f g p : Term n) : Formula 1 n :=
  rt_lower_m φ A R (fun i=>[f,g,p].get i)
private theorem triple_closed {n} (φ : Rt_form_m 3) (A R f g p : Term n)
    (a : A.freeSupport=[]) (r : R.freeSupport=[]) (u : f.freeSupport=[])
    (v : g.freeSupport=[]) (t : p.freeSupport=[]) : (tripleRead φ A R f g p).FreeClosed :=
  rt_lower_closed_l φ A R _ a r (Fin.cases u (Fin.cases v (Fin.cases t (fun i=>i.elim0))))
private theorem triple_sat (E : Extensional M) {n} (φ : Rt_form_m 3) (ρ : Env M n) (A R f g p : Term n) :
    Formula.satisfies ρ (tripleRead φ A R f g p) ↔
      Rt_truth_d (A.eval ρ) (R.eval ρ) φ (fun i=>[f.eval ρ,g.eval ρ,p.eval ρ].get i) := by
  have eq : (fun i : Fin 3=>([f,g,p].get i).eval ρ) = (fun i=>[f.eval ρ,g.eval ρ,p.eval ρ].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  exact (rt_lower_sat_l E φ ρ A R _).trans (Iff.of_eq (congrArg (Rt_truth_d (A.eval ρ) (R.eval ρ) φ) eq))

 theorem gh_norm_hartogs_first_preorder {w R f g S C Ω : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g) (ts : M.TransitiveSet S)
    (first : Jh_step_d S C) (rs : M.mem R S) (hartogs : M.IsHartogsNumber J Ω w) :
    ∃ D T h L, M.mem D C ∧ M.mem T C ∧ GhNormActualRanking Z D T h Ω ∧
      M.mem L C ∧ GhNormPartialNames (M:=M) R D L := by
  obtain ⟨rud,sub,_⟩ := jh_step_spec_l K₁ first
  have ru := sub R rs
  have tr := jh_step_transitive_l K₁ ts first
  have fu := sub f (ts R rs f ((real.2 f).mpr (fn0_function_l K idx.fst)))
  have gu := sub g (ts R rs g ((real.2 g).mpr (fn0_function_l K idx.snd)))
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real rud ru
  obtain ⟨z,ez,zw⟩ := real.1.1.1
  have zu := tr w wu z zw
  let ρ : Env M 4 := ⟨fun i=>[z,R,f,g].get i,fun _=>z⟩
  let ψ : Delta0UnarySchema 4 := {
    code := closedₛ[triple_closed _ _ _ _ _ _ rfl rfl rfl rfl rfl]
      tripleRead ghNormCountableOrdinalTest (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ rt_lower_delta_l .. }
  obtain ⟨D,du,filter⟩ := gh_norm_successor_separation Z ts first ru ψ ρ
    (Fin.cases zu (Fin.cases ru (Fin.cases fu (Fin.cases gu (fun i=>i.elim0)))))
  have readD p : M.mem p D ↔ M.mem p R ∧ ∃ i, M.mem i Ω ∧ GhHcLeaf (M:=M) w z f g p i := by
    rw [filter p];apply and_congr_right;intro pr
    apply Iff.trans _ (gh_norm_countable_ordinal_code_read Z real idx dc ez zw pr hartogs)
    simp only [ψ,schema_eval];apply triple_sat;exact Z.1
  obtainₛ (point) h,hf,edges := ⟪p ∈ D ↦ i ∈ Ω | GhHcLeaf(w,z,f,g,p,i)⟫ using J
  case value =>
    intro p pd
    obtain ⟨i,io,pi⟩ := ((readD p).mp pd).2
    exact ⟨i,io,pi,fun _ pj=>gh_hc_leaf_unique Z real idx ez zw pi pj⟩
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ[ghRTFour_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl]
      ghRTFour_m kc_mem_t (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ rt_lower_delta_l .. }
  obtain ⟨T,tu,tt⟩ := gh_norm_successor_binary Z ts first du du φ ρ
    (Fin.cases zu (Fin.cases ru (Fin.cases fu (Fin.cases gu (fun i=>i.elim0)))))
  have rank : GhNormActualRanking Z D T h Ω := by
    refine ⟨hartogs.1,hf,?_,?_⟩
    · intro i io
      obtain ⟨p,pr,name⟩ := gh_hc_leaf_onto Z real idx zw hartogs io
      have pd := (readD p).mpr ⟨pr,i,io,name⟩
      exact ⟨p,pd,(edges p i).mpr ⟨pd,name⟩⟩
    · intro p q i j pd qd pi qj
      obtain ⟨_,AP,VP,FP,hp⟩ := (edges p i).mp pi
      obtain ⟨_,AQ,VQ,FQ,hq⟩ := (edges q j).mp qj
      have test : Rd_entry_d p q T ↔ GhRTFour (M:=M) kc_mem_t z R f g p q := by
        rw [tt p q pd qd];simp only [φ,schema_eval];apply ghRTFour_sat_l;exact Z.1
      exact test.trans (kc_mem_truth_l Z real.1 idx ez zw (fun t tf=>(real.2 t).mpr (fn0_function_l K tf)) hp hq)
  let δ : Delta0BinarySchema 0 := { code := closedₛ Formula.extensionalEq (.bound 1) .newest, delta0 := deltaₛ .atom .. }
  let η : Env M 0 := ⟨fun i=>i.elim0,fun _=>z⟩
  obtain ⟨L,lu,ident⟩ := gh_norm_successor_binary Z ts first ru du δ η fun i=>i.elim0
  have idread {p q} (pr : M.mem p R) (qd : M.mem q D) : Rd_entry_d p q L ↔ p=q := by
    rw [ident p q pr qd];simp only [δ,schema_eval,Formula.satisfies_extensionalEq_iff_eq Z.1];rfl
  refine ⟨D,T,h,L,du,tu,rank,lu,?_,?_⟩
  · intro p pd
    have pr := ((readD p).mp pd).1
    exact ⟨p,pr,(idread pr pd).mpr rfl⟩
  · intro p pr x xd y yd px py
    exact (gh_norm_obj_eq Z).mpr (((idread pr xd).mp px).symm.trans ((idread pr yd).mp py))

attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead
 theorem gh_norm_selected_above_omega_one {b : Basis M} {R x f g H B P S β U t Ω : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    (hartogs : M.IsHartogsNumber J Ω b.w) :
    ∃ α V, Ja_d S α V ∧ M.SuccessorOf β α ∧ M.mem Ω α := by
  obtain ⟨α,V,v,next,_,bound⟩ := gh_norm_selected_early_bound Z bs dc idx xr sel
  obtain ⟨C,first⟩ := jh_step_exists_l K₁ S
  have seed := sel.genuine.seed
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  obtain ⟨D,T,h,L,du,tu,rank,lu,names⟩ := gh_norm_hartogs_first_preorder Z bs.reals dc idx seed.transitive first rs hartogs
  exact ⟨α,V,v,next,bound _ _ _ _ _ _ first du tu rank
    (gh_norm_first_step_subset Z first v.1 next sel.genuine.level.2 L lu) names⟩

#print axioms gh_norm_hartogs_first_preorder
#print axioms gh_norm_selected_above_omega_one
end UltimateL.Intro.RankMarker
