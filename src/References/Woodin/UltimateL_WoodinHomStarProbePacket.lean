import UltimateL_WoodinWilsonProbeSeed
import UltimateL_WoodinCleanHomBirth

/-! Evaluate the native-seed construction on an arbitrary Hom-star
member, rather than presupposing a lower pair, its names, its native
rank, or the cardinal preservation needed by certificate descent. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows UltimateL.CaptureModel UltimateL.Prelim UltimateL.CoveringInternal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop} (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "O" => Levy.poset Z hi
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l O Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (eg : ∀ x, Gval_d M P U P G x (e.map x))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

private theorem stage_cardinal (s : Stage) (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) :
    s.model.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map δ) := by
  obtain ⟨ν,vd,inf,αbound,_⟩ := ZF.common_cardinal_l I Z reg.isCardinal.1 wd s.lt wd
  have kb := ZF.infinite_product_l I Z hw inf αbound inf.2 s.low.positions
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct Z I s.K₀ s.α
  have xb := ZF.infinite_product_l I Z hw inf kb αbound prod
  have sm : M.CardinalLessOrEqual I s.P₀ ν := by
    apply YesMetaZFC.SetTheory.Pmax.Prep.finite_subsets_card_le_l I Z hw inf xb
    intro p hp
    have fn := ((s.low.conditions p).mp hp).1
    refine ⟨fun z hz => ?_,fn.2⟩
    obtain ⟨a,b,en⟩ := fn.1.1.1 z hz
    have ab := fn.1.2 a b ⟨z,en,hz⟩
    exact (prod z).mpr ⟨a,ab.1,b,ab.2,en⟩
  obtain ⟨p,hp⟩ := s.gen.inhabited
  let ord := Levy.poset Z s.low
  obtain ⟨j,ck,_,_⟩ := check_map_l ord Z s.gen hp
  have eq : j = s.j.map := funext fun z => (gval_check_map_l ord Z s.gen hp j ck z (s.j.map z)).mp (s.ground z)
  subst j
  exact (small_regular_l ord C s.gen hw wd vd sm hp s.j.map s.j.inj s.j.full ck reg).isCardinal

include eg in
/-- For each actual final probe tuple and budget, the same ground
supercompact seed contains the *named* native pair for this Hom-star
member. Its two actual original-universe projections read exactly A,
and the native cut forces cover for each of its own small posets. -/
theorem hom_star_native_probe_packet
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d I)
    (sc : UltimateL.Intro.SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {A : E.Domain} (hom : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A)
    {μ : M.Domain} (oμ : M.IsOrdinal μ) {n : Nat} (v : Fin n → E.Domain) :
    ∃ Ω Q F, M.IsOrdinal Ω ∧ M.IsCartesianProduct I Q w Ω ∧ Fseq_space_d I w Q F ∧
      ∃ s : Stage, ∃ T S R₀ X : s.model.Domain,
        GroundPair (ZFC.models_zf_l s.zfc) (s.j.map w) R₀ X (s.j.map Ω) (s.j.map Q) (s.j.map F) T S ∧
        (∀ x, Fn0_d (e.map w) (e.map w) x →
          (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (s.i.map T) x ↔ E.mem x A) ∧
          (Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (s.i.map S) x ↔ ¬ E.mem x A)) ∧
        ∃ D, V_d I δ D ∧ M.mem s.P₀ D ∧ M.mem s.R₀ D ∧ ReadsAllNames C e s ∧ ∃ θ V, M.mem D V ∧ M.IsRegularCardinal I θ ∧ M.IsStrongLimitCardinal I θ ∧ V_d I θ V ∧
          M.mem μ V ∧ M.mem Ω V ∧ M.mem Q V ∧ M.mem F V ∧ M.mem s.α V ∧ M.mem s.K₀ V ∧
          NativeWilsonAt C e s (fun k => [s.j.map Ω,s.j.map Q,s.j.map F,T,S].get k) X V ∧
          (∃ τ : Fin n → M.Domain, ∀ k, M.mem (τ k) V ∧ Qval_d M P U P G (τ k) (v k)) ∧
          ∃ B L, ∃ m : FineNormal I δ V B L,
            let D := nu_structure_l I m.ultra.1 Z
            let CD := nu_models_zfc_l C m.ultra
            ∃ (j : M.Domain → D.Domain) (z : D.Domain), ∃ _h : UltimateL.CaptureModel.Seed C CD δ V j z,
              (∀ x, Nu_image_d I m.ultra.1 x (j x)) ∧
              ∀ {W π σ c}, CutCopy M D V j z W π σ c → D.mem (c μ) (j δ) := by
  obtain ⟨reg,sl,_⟩ := UltimateL.Prelim.inaccessible C sc
  obtain ⟨D,dRank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtain ⟨Ω,Q,F,oΩ,q,f,s,pD,uD,live,T,S,R₀,X,pair,cov,signs⟩ := clean_birth_of_hom_star C hi g e eg hw wd reg sl dRank hom
  have high : UnboundedInaccessibles C := by
    intro a oa
    obtain ⟨Δ,ad,woodin⟩ := pc a oa
    obtain ⟨θ,at',_,_,regular,strong⟩ := woodin_inaccessible_above_l I C hw woodin ad
    exact ⟨θ,at',regular,strong⟩
  let entries : Fin 6 → M.Domain := fun k => [Ω,Q,F,s.α,s.K₀,D].get k
  obtain ⟨B₀,_,mem⟩ := ZF.finite_params_l I Z hw entries
  obtain ⟨θ,V,rg,sl',rank,μV,bv,native,names,seed⟩ :=
    fine_probe_seed_with_native_pair C e hi g eg count high sc hw oμ v B₀ s (stage_cardinal C e s hw wd reg) pair cov
  have all k : M.mem (entries k) V := v_transitive_l I rank B₀ bv (entries k) ((mem _).mpr ⟨k,rfl⟩)
  exact ⟨Ω,Q,F,oΩ,q,f,s,T,S,R₀,X,pair,signs,D,dRank,pD,uD,live,θ,V,all 5,rg,sl',rank,μV,all 0,all 1,all 2,all 3,all 4,native,names,seed⟩

#print axioms hom_star_native_probe_packet
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
