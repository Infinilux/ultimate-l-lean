import UltimateL_SteelRecovery

/-! Arbitrarily high completeness and the remaining homogeneity
theorems. Soundness is used only in the ground, via elementarity. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v
variable {M : Structure.{u}}

set_predicate LabelFormula / labelFormula_m (w Q) in M :=
  ⟪(∃ S, fn0_sat_l(w,S,Q)) ∧
    (∀ s, (∃ k ∈ w, fn0_sat_l(k,w,s)) ↔ ∃ n ∈ w, rd_entry0_sat_l(n,s,Q)) ∧
    ∀ n m s, rd_entry0_sat_l(n,s,Q) → rd_entry0_sat_l(m,s,Q) →
      Formula.satisfies_extensionalEq_iff_eq(n,m)⟫

set_predicate RepFormula / repFormula_m (w R A T) in M :=
  ⟪∃ X Q p S G, LabelFormula(w,Q) ∧ fn0_sat_l(X,X,p) ∧ fn0_sat_l(w,S,G) ∧
    (∀ n μ, rd_entry0_sat_l(n,μ,G) → GoodMeasure(X,T,μ)) ∧
    (∀ x ∈ R, ∀ n m μ ρ, rd_entry0_sat_l(n,μ,G) → rd_entry0_sat_l(m,ρ,G) →
      Step(Q,x,n,m) → Projection(μ,ρ,p)) ∧
    ∀ x ∈ R, x ∈ A ↔ ¬ BadBranch(w,X,Q,p,G,x)⟫

set_predicate SoundFormula / soundFormula_m (w R Γ) in M :=
  ⟪∀ A, A ⊆ R → (∀ T, RepFormula(w,R,A,T)) → A ∈ Γ⟫

theorem rep_formula (w R A T : M.Domain) :
    RepFormula (M := M) w R A T ↔ Represents (M := M) w R A T := Iff.rfl

/-- The outstanding internal implication. It has no reference to
a forcing extension or a stationary tower. -/
def Sound (w R : M.Domain) : Prop :=
  ∀ A, M.MemberSubset A R → (∀ T, Represents (M := M) w R A T) →
    UniversalBaire (M := M) w R A

theorem sound_image {N : Structure.{v}} (z : M.Models ZF) (zn : N.Models ZF)
    (j : M.Domain → N.Domain) (el : Elementary j) {w R Γ : M.Domain}
    (sound : Sound (M := M) w R) (good : TopGamma (M := M) w R Γ) :
    ∀ A, N.MemberSubset A (j R) → (∀ T, Represents (M := N) (j w) (j R) A T) →
      N.mem A (j Γ) := by
  let r : Env M 3 := ⟨fun n => [w,R,Γ].get n,fun _ => w⟩
  have src : SoundFormula (M := M) w R Γ := fun A sub h => (good A).mpr ⟨sub,sound A sub h⟩
  exact (soundFormula_sat_l zn.1 (image_env_l j r) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (soundFormula_m_freeClosed _ _ _ rfl rfl rfl) r).mp
      ((soundFormula_sat_l z.1 r (.bound 0) (.bound 1) (.bound 2)).mpr src))

theorem CompleteOn.restrict (z : M.Models ZF) {S T μ X : M.Domain}
    (closed : CompleteOn (M := M) T μ) (sub : M.MemberSubset S T) (large : M.mem X μ) :
    CompleteOn (M := M) S μ := by
  let K := kp_pair_l (ZF.modelsKP z)
  intro F ff
  obtainₛ (point) H,fh,law := ⟪k ∈ T ↦ A ∈ μ |
    (k ∈ S ∧ rd_entry0_sat_l(k,A,F)) ∨ (k ∉ S ∧ A = X)⟫ using K
  case value =>
    intro k _
    by_cases h : M.mem k S
    · obtain ⟨A,ha,ka⟩ := ff.2.1 _ h
      exact ⟨A,ha,Or.inl ⟨h,ka⟩,fun B hb =>
        unique_edge ff ka (hb.resolve_right (fun no => no.1 h)).2⟩
    · exact ⟨X,large,Or.inr ⟨h,rfl⟩,fun B hb => (hb.resolve_left (fun yes => h yes.1)).2.symm⟩
  obtain ⟨B,hb,read⟩ := closed H (fn0_of_function_l (ZF.modelsKP z) fh)
  refine ⟨B,hb,fun k A ka => ?_⟩
  have hk := (ff.bound_l ka).1
  exact read k A ((law k A).mpr ⟨sub k hk,Or.inl ⟨hk,ka⟩⟩)

theorem Represents.restrict (z : M.Models ZF) {w R A S T : M.Domain}
    (rep : Represents (M := M) w R A T) (sub : M.MemberSubset S T) :
    Represents (M := M) w R A S := by
  obtain ⟨X,Q,p,B,G,l,f,g,good,proj,test⟩ := rep
  refine ⟨X,Q,p,B,G,l,f,g,fun n μ h => ?_,proj,test⟩
  obtain ⟨u,c⟩ := good n μ h
  exact ⟨u,c.restrict z sub u.1.2.1⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P U : M.Domain} {J : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (g : Generic_d M P U P J)
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P)
    (a : CountablePresentation CM order g)
local_alias "N" => ft_structure_l Z order g
local_alias "D" => extension_l M Z P U P J
local_alias "O" => ct_order_l Z carrier order
local_alias "CD" => preserves_zfc_l O CM g
local_alias "ZD" => preserves_zf_l O Z g
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l CM hw rank (Ct_carrier_d.refines_l I carrier) order g)

include hw wd rank carrier

/-- Different systems at different bounds recover the same set by
injectivity. Any internal index set lies below a constant rank image. -/
theorem recover_all {R : M.Domain} {A : D.Domain}
    (sub : D.MemberSubset A (a.i.map (a.j R)))
    (src : ∀ T, Source CM order g a w R T A) :
    ∃ B, a.i.map B = A ∧ N.MemberSubset B (a.j R) ∧
      ∀ T, Represents (M := N) (a.j w) (a.j R) B T := by
  obtain ⟨B,eq,bx,_⟩ := recover_system CM order g hw wd rank carrier a sub (src w)
  refine ⟨B,eq,bx,fun T => ?_⟩
  obtain ⟨θ,W,jW,_,_,rW,image,ht,_⟩ := ct_rank_pair_cover_l CM hw wd carrier order g T T
  have trans := ct_image_transitive_l CM hw rank carrier order g (v_transitive_l I rW) image
  have pts p (hp : J p) : ∃ x, M.mem x p := by
    obtain ⟨_,_,_,_,stat⟩ := ((carrier p).mp (g.proper p hp).1).1
    exact stat.2.2.1
  have same := (ft_image_eq_l Z order g pts image (a.image W)).mpr rfl
  obtain ⟨B',eq',_,rep⟩ := recover_system CM order g hw wd rank carrier a sub (src W)
  have id := a.i.inj (eq'.trans eq.symm)
  subst B'
  exact rep.restrict ZN (fun x hx => same ▸ trans T ht x hx)

/-- The two homogeneity inputs are explicit. The first lives in
the ground alone and the second supplies systems in the extension. -/
theorem steel_of_homogeneity {R Γ : M.Domain} (good : TopGamma (M := M) w R Γ)
    (sound : Sound (M := M) w R)
    (represent : ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
      UniversalBaire (M := D) (a.i.map (a.j w)) (a.i.map (a.j R)) A →
      ∀ T, Source CM order g a w R T A) :
    SteelInclusion CM order g a (w := w) R Γ := by
  intro A sub ub
  obtain ⟨B,eq,bx,all⟩ := recover_all CM order g hw wd rank carrier a sub (represent A sub ub)
  have el : Elementary a.j := countable_elementary CM order g hw rank carrier a
  exact (a.i.full _ _).mpr ⟨B,sound_image Z ZN a.j el sound good B bx all,eq⟩

end UltimateL.Sealing.Measure
