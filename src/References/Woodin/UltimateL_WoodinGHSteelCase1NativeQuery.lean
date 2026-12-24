import UltimateL_WoodinDerivedHCFirstRead
import YesMetaZFC.SetTheory.Pmax.Parameter.HCExternalImage


/-! The ordinary, native ground query τ in DMT 6.4 Case 1.
The sole packed parameter is the two original positive tree triples
and the fixed real x₀. Its two predicates are recomputed over the
actual real set in the queried model. There is no selected-name
forcing, symmetric quotient, or substituted witness matrix in τ. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax Relative LargeCardinal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhSteelNativeProjection / ghSteelNativeProjection_m (w Q F T R A) in M using I :=
  ⟪∀ y, y ∈ A ↔ y ∈ R ∧ tp_projection_sat_l(w,w,Q,F,T,y)⟫

set_predicate GhSteelNativeTree / ghSteelNativeTree_m (w Q F T) in M using I, K, Z.1 :=
  ⟪∃ κ, KP.ord0_sat_l(κ) ∧ Formula.satisfies_isCartesianProduct_iff(Q,w,κ) ∧
    fseq_space_sat_l(w,Q,F) ∧ Tree_d(F,T)⟫

set_predicate GhSteelNativeSeed / ghSteelNativeSeed_m (C R S) in M :=
  ⟪∃ p, pair_sat_l(p,C,R) ∧ tc_sat_l(p,S)⟫

-- The uncompressed input fields are w,Q₁,F₁,T₁,Q₂,F₂,T₂,x₀,u.
-- R,A,C,S are bound. The original ψ row has A,C,u,x₀.
/- Literal nested ground pairs, in field order Q₁,F₁,T₁,Q₂,F₂,T₂,x₀. -/
set_predicate GhSteelNativeFields / ghSteelNativeFields_m (a Q₁ F₁ T₁ Q₂ F₂ T₂ x₀) in M :=
  ⟪∃ u v t p q, kpair0_sat_l(a,Q₁,u) ∧ kpair0_sat_l(u,F₁,v) ∧
    kpair0_sat_l(v,T₁,t) ∧ kpair0_sat_l(t,Q₂,p) ∧ kpair0_sat_l(p,F₂,q) ∧ kpair0_sat_l(q,T₂,x₀)⟫

include Z in
theorem gh_steel_native_fields_exists (Q₁ F₁ T₁ Q₂ F₂ T₂ x₀ : M.Domain) :
    ∃ a, GhSteelNativeFields a Q₁ F₁ T₁ Q₂ F₂ T₂ x₀ := by
  obtain ⟨q,hq⟩ := I.total T₂ x₀
  obtain ⟨p,hp⟩ := I.total F₂ q
  obtain ⟨t,ht⟩ := I.total Q₂ p
  obtain ⟨v,hv⟩ := I.total T₁ t
  obtain ⟨u,hu⟩ := I.total F₁ v
  obtain ⟨a,ha⟩ := I.total Q₁ u
  exact ⟨a,u,v,t,p,q,ha,hu,hv,ht,hp,hq⟩

theorem gh_steel_native_fields_unique {a Q₁ F₁ T₁ Q₂ F₂ T₂ x₀ Q₁' F₁' T₁' Q₂' F₂' T₂' x₀' : M.Domain}
    (h : GhSteelNativeFields a Q₁ F₁ T₁ Q₂ F₂ T₂ x₀)
    (h' : GhSteelNativeFields a Q₁' F₁' T₁' Q₂' F₂' T₂' x₀') :
    Q₁=Q₁' ∧ F₁=F₁' ∧ T₁=T₁' ∧ Q₂=Q₂' ∧ F₂=F₂' ∧ T₂=T₂' ∧ x₀=x₀' := by
  obtain ⟨u,v,t,p,q,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  obtain ⟨u',v',t',p',q',k₁,k₂,k₃,k₄,k₅,k₆⟩ := h'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h₁ k₁
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h₂ k₂
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h₃ k₃
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h₄ k₄
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h₅ k₅
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M h₆ k₆
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem gh_steel_native_fields_image {N : Structure.{u}} (e : FullMap M N)
    {a Q₁ F₁ T₁ Q₂ F₂ T₂ x₀ : M.Domain}
    (h : GhSteelNativeFields a Q₁ F₁ T₁ Q₂ F₂ T₂ x₀) :
    GhSteelNativeFields (e.map a) (e.map Q₁) (e.map F₁) (e.map T₁) (e.map Q₂)
      (e.map F₂) (e.map T₂) (e.map x₀) := by
  obtain ⟨u,v,t,p,q,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact ⟨e.map u,e.map v,e.map t,e.map p,e.map q,image_kpair_l e.map e.full h₁,image_kpair_l e.map e.full h₂,
    image_kpair_l e.map e.full h₃,image_kpair_l e.map e.full h₄,image_kpair_l e.map e.full h₅,
    image_kpair_l e.map e.full h₆⟩


attribute [local irreducible] hcFirstRead_m

private def nativeFirstSlots (i : Fin 8) : Fin 13 :=
  [2,3,4,0,2,1,12,11].get i

noncomputable def ghSteelCase1NativeQuery_m (φ : HcTwoFormula 0) (ψ : Formula 1 4) : Formula 1 9 :=
  .existsE (.existsE (.existsE (.existsE
    (.conj (baire_m (𝒞 := kpair_convention_l) (.bound 4) (.bound 3))
      (.conj (ghSteelNativeTree_m (.bound 4) (.bound 5) (.bound 6) (.bound 7))
        (.conj (ghSteelNativeTree_m (.bound 4) (.bound 8) (.bound 9) (.bound 10))
          (.conj (ghSteelNativeProjection_m (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 3) (.bound 2))
            (.conj (ghSteelNativeProjection_m (.bound 4) (.bound 8) (.bound 9) (.bound 10) (.bound 3) (.bound 1))
              (.conj (ghSteelNativeSeed_m (.bound 1) (.bound 3) .newest)
                ((hcFirstRead_m φ ψ).rename nativeFirstSlots))))))))))

attribute [local irreducible] ghSteelCase1NativeQuery_m

theorem gh_steel_case1_native_query_closed (φ : HcTwoFormula 0) (ψ : Formula 1 4)
    (cl : ψ.FreeClosed) : (ghSteelCase1NativeQuery_m φ ψ).FreeClosed := by
  simp only [ghSteelCase1NativeQuery_m,Definitional.Formula.FreeClosed]
  exact ⟨baire_m_freeClosed _ _ rfl rfl,
    ghSteelNativeTree_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    ghSteelNativeTree_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    ghSteelNativeProjection_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    ghSteelNativeProjection_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
    ghSteelNativeSeed_m_freeClosed _ _ _ rfl rfl rfl,
    (Definitional.Formula.freeClosed_rename _ _).mpr (hcFirstRead_closed φ ψ cl)⟩

private def nativePackedSlots (i : Fin 9) : Fin 10 :=
  [7,6,5,4,3,2,1,0,9].get i

/-- τ(w,a,u), with a the genuine nested pair of the original two
positive tree triples and the fixed x₀, and u the queried real. -/
noncomputable def ghSteelCase1NativeTau_m (φ : HcTwoFormula 0) (ψ : Formula 1 4) : Formula 1 3 :=
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE
    (.conj (ghSteelNativeFields_m (.bound 8) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest)
      ((ghSteelCase1NativeQuery_m φ ψ).rename nativePackedSlots))))))))

attribute [local irreducible] ghSteelCase1NativeTau_m

theorem gh_steel_case1_native_tau_closed (φ : HcTwoFormula 0) (ψ : Formula 1 4)
    (cl : ψ.FreeClosed) : (ghSteelCase1NativeTau_m φ ψ).FreeClosed := by
  simp only [ghSteelCase1NativeTau_m,Definitional.Formula.FreeClosed]
  exact ⟨ghSteelNativeFields_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl,
    (Definitional.Formula.freeClosed_rename _ _).mpr (gh_steel_case1_native_query_closed φ ψ cl)⟩

include Z in
set_option maxHeartbeats 2200000 in
theorem gh_steel_case1_native_query_sat (φ : HcTwoFormula 0) (ψ : Formula 1 4)
    (ρ : Env M 9) :
    Formula.satisfies ρ (ghSteelCase1NativeQuery_m φ ψ) ↔
      ∃ R A C S, Baire_d I (ρ.bound 0) R ∧
        GhSteelNativeTree Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) ∧
        GhSteelNativeTree Z (ρ.bound 0) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) ∧
        GhSteelNativeProjection Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) R A ∧
        GhSteelNativeProjection Z (ρ.bound 0) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) R C ∧
        GhSteelNativeSeed C R S ∧
        Formula.satisfies
          (⟨fun i=>[A,R,ρ.bound 0,S,A,C,ρ.bound 8,ρ.bound 7].get i,ρ.free⟩ : Env M 8)
          (hcFirstRead_m φ ψ) := by
  simp only [ghSteelCase1NativeQuery_m,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_rename]
  refine exists_congr fun R => exists_congr fun A => exists_congr fun C => exists_congr fun S => ?_
  let σ := (((ρ.push R).push A).push C).push S
  refine and_congr (baire_sat_l I Z.1 σ (.bound 4) (.bound 3)) ?_
  refine and_congr (ghSteelNativeTree_sat_l Z σ (.bound 4) (.bound 5) (.bound 6) (.bound 7)) ?_
  refine and_congr (ghSteelNativeTree_sat_l Z σ (.bound 4) (.bound 8) (.bound 9) (.bound 10)) ?_
  refine and_congr (ghSteelNativeProjection_sat_l Z Z.1 σ (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 3) (.bound 2)) ?_
  refine and_congr (ghSteelNativeProjection_sat_l Z Z.1 σ (.bound 4) (.bound 8) (.bound 9) (.bound 10) (.bound 3) (.bound 1)) ?_
  refine and_congr (ghSteelNativeSeed_sat_l Z.1 σ (.bound 1) (.bound 3) .newest) ?_
  have env : σ.reindex nativeFirstSlots =
      (⟨fun i=>[A,R,ρ.bound 0,S,A,C,ρ.bound 8,ρ.bound 7].get i,ρ.free⟩ : Env M 8) := by
    change (⟨_,_⟩ : Env M 8) = ⟨_,_⟩
    apply congrArg (fun b => (⟨b,ρ.free⟩ : Env M 8))
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))))))
  change Formula.satisfies (σ.reindex nativeFirstSlots) _ ↔ _
  rw [env]

include Z in
set_option maxHeartbeats 2400000 in
theorem gh_steel_case1_native_tau_sat (φ : HcTwoFormula 0) (ψ : Formula 1 4) (w a u : M.Domain) :
    Formula.satisfies (⟨fun i=>[w,a,u].get i,fun _=>w⟩ : Env M 3) (ghSteelCase1NativeTau_m φ ψ) ↔
      ∃ Q₁ F₁ T₁ Q₂ F₂ T₂ x₀, GhSteelNativeFields a Q₁ F₁ T₁ Q₂ F₂ T₂ x₀ ∧
        Formula.satisfies (⟨fun i=>[w,Q₁,F₁,T₁,Q₂,F₂,T₂,x₀,u].get i,fun _=>w⟩ : Env M 9)
          (ghSteelCase1NativeQuery_m φ ψ) := by
  simp only [ghSteelCase1NativeTau_m,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_rename,ghSteelNativeFields_sat_l Z.1]
  refine exists_congr fun Q₁ => exists_congr fun F₁ => exists_congr fun T₁ =>
    exists_congr fun Q₂ => exists_congr fun F₂ => exists_congr fun T₂ => exists_congr fun x₀ => ?_
  let ρ : Env M 3 := ⟨fun i=>[w,a,u].get i,fun _=>w⟩
  let σ := ((((((ρ.push Q₁).push F₁).push T₁).push Q₂).push F₂).push T₂).push x₀
  have eq : σ.reindex nativePackedSlots =
      (⟨fun i=>[w,Q₁,F₁,T₁,Q₂,F₂,T₂,x₀,u].get i,fun _=>w⟩ : Env M 9) := by
    change (⟨_,_⟩ : Env M 9) = ⟨_,_⟩
    apply congrArg (fun b => (⟨b,fun _=>w⟩ : Env M 9))
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))))))))
  change (_ ∧ Formula.satisfies (σ.reindex nativePackedSlots) _) ↔ _
  rw [eq]
  exact Iff.rfl

include Z in
set_option maxHeartbeats 3000000 in
/-- In any actual ZF model with these two positive trees, the packed
native query reads the ordinary first stage with exactly the actual
two projections and the actual relative seed. -/
theorem gh_steel_case1_native_tau_read {w a u Q₁ F₁ T₁ Q₂ F₂ T₂ x₀ R A C S : M.Domain}
    (φ : HcTwoFormula 0) (ψ : Formula 1 4)
    (fields : GhSteelNativeFields a Q₁ F₁ T₁ Q₂ F₂ T₂ x₀)
    (reals : Baire_d I w R)
    (tree₁ : GhSteelNativeTree Z w Q₁ F₁ T₁) (tree₂ : GhSteelNativeTree Z w Q₂ F₂ T₂)
    (read₁ : GhSteelNativeProjection Z w Q₁ F₁ T₁ R A)
    (read₂ : GhSteelNativeProjection Z w Q₂ F₂ T₂ R C) (seed : GhSteelNativeSeed C R S) :
    Formula.satisfies (⟨fun i=>[w,a,u].get i,fun _=>w⟩ : Env M 3) (ghSteelCase1NativeTau_m φ ψ) ↔
      Formula.satisfies (⟨fun i=>[A,R,w,S,A,C,u,x₀].get i,fun _=>w⟩ : Env M 8) (hcFirstRead_m φ ψ) := by
  refine (gh_steel_case1_native_tau_sat Z φ ψ w a u).trans ?_
  constructor
  · rintro ⟨Q₁',F₁',T₁',Q₂',F₂',T₂',x₀',fields',hit⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_steel_native_fields_unique fields fields'
    obtain ⟨R',A',C',S',r',_,_,p₁,p₂,s',yes⟩ :=
      (gh_steel_case1_native_query_sat Z φ ψ _).mp hit
    obtain rfl : R'=R := baire_unique_l I Z.1 r' reals
    obtain rfl : A'=A := Z.1.eq_of_same_members A' A (fun y=>(p₁ y).trans (read₁ y).symm)
    obtain rfl : C'=C := Z.1.eq_of_same_members C' C (fun y=>(p₂ y).trans (read₂ y).symm)
    obtain ⟨p,hp,ht⟩ := s'
    obtain ⟨q,hq,hs⟩ := seed
    have eq : p=q := Z.1.eq_of_same_members p q (fun x=>(hp x).trans (hq x).symm)
    subst q
    obtain rfl : S'=S := tc_unique_l Z.1 ht hs
    exact yes
  · intro yes
    exact ⟨Q₁,F₁,T₁,Q₂,F₂,T₂,x₀,fields,(gh_steel_case1_native_query_sat Z φ ψ _).mpr
      ⟨R,A,C,S,reals,tree₁,tree₂,read₁,read₂,seed,yes⟩⟩

include Z in
set_option maxHeartbeats 1200000 in
/-- Actual Separation in the native ground supplies Bψ, the subset
of its original reals whose payoff is τ. This is the precise
ground-read premise of native signed tree production. -/
theorem gh_steel_case1_native_payoff {w R a : M.Domain}
    (real : Baire_d I w R) (φ : HcTwoFormula 0) (ψ : Formula 1 4) (cl : ψ.FreeClosed) :
    ∃ B, M.MemberSubset B R ∧ ∀ u, Fn0_d w w u →
      (M.mem u B ↔ Formula.satisfies (⟨fun i=>[w,a,u].get i,fun _=>w⟩ : Env M 3)
        (ghSteelCase1NativeTau_m φ ψ)) := by
  let τ := ghSteelCase1NativeTau_m φ ψ
  let slots : Fin 3 → Fin 3 := fun i=>[1,2,0].get i
  let test : UnarySchema 2 := ⟨closedₛ[(Definitional.Formula.freeClosed_rename _ _).mpr
    (gh_steel_case1_native_tau_closed φ ψ cl)] τ.rename slots⟩
  let ρ : Env M 2 := ⟨fun i=>[w,a].get i,fun _=>w⟩
  obtain ⟨B,read⟩ := ZF.separates_l Z test ρ R
  refine ⟨B,fun u ub=>((read u).mp ub).1,?_⟩
  intro u uf
  refine (read u).trans ((and_iff_right ((real.2 u).mpr (fn0_function_l K uf))).trans ?_)
  simp only [test,schema_eval,Formula.satisfies_rename]
  have eq : (ρ.push u).reindex slots = (⟨fun i=>[w,a,u].get i,fun _=>w⟩ : Env M 3) := by
    change (⟨_,_⟩ : Env M 3) = ⟨_,_⟩
    apply congrArg (fun b => (⟨b,fun _=>w⟩ : Env M 3))
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
  rw [eq]

#print axioms gh_steel_case1_native_tau_closed
#print axioms gh_steel_case1_native_tau_read
#print axioms gh_steel_case1_native_payoff
end UltimateL.Intro.RankMarker
