import UltimateL_SteelHomogeneous

/-! One completeness bound suffices in the source representation. -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}}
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

local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map
/-- Only the support and its projection need to be old. The list of
measures is an extension set. Q numbers finite strings in the target. -/
def Normalized (w R T : M.Domain) (A : D.Domain) : Prop :=
  ∃ X p Q S G, Fn0_d (M := M) X X p ∧ Labels (M := N) (j w) Q ∧
    Fn0_d (M := D) (e w) S G ∧
    (∀ n ν, Rd_entry_d (M := D) n ν G →
      FilterZF.Maximal_d (ℳ := D) (e X) ν ∧ CompleteOn (M := D) (e T) ν) ∧
    (∀ x, D.mem x (i (j R)) → ∀ n m ν ρ, Rd_entry_d (M := D) n ν G →
      Rd_entry_d (M := D) m ρ G → Step (M := D) (i Q) x n m → Projects (M := D) ν ρ (e p)) ∧
    ∀ x, D.mem x (i (j R)) → (D.mem x A ↔ ¬ BadBranch (M := D) (e w) (e X) (i Q) (e p) G x)

include carrier in
theorem enough {R : M.Domain} {A : D.Domain}
    (all : ∀ T, Normalized CM order g a w R T A) (T : M.Domain) :
    Source CM order g a w R T A := by
  obtainₛ L,pow := ⟪𝒫(P)⟫
  obtainₛ B,un := ⟪⋃P⟫
  obtainₛ H,lh := ⟪T ∪ L⟫
  obtainₛ K,pk := ⟪P ∪ B⟫
  obtainₛ W,allW := ⟪H ∪ K⟫
  obtain ⟨X,p,Q,S,G,fp,labels,fg,good,proj,test⟩ := all W
  refine ⟨X,p,Q,S,G,L,fp,labels,pow,fg,fun n ν h => ?_,proj,test⟩
  obtain ⟨ultra,c⟩ := good n ν h
  have down (Y : M.Domain) (sub : M.MemberSubset Y W) :=
    c.restrict ZD (mapped_sub a.e sub) ultra.1.2.1
  exact ⟨ultra,down T (fun x hx => (allW x).mpr (.inl ((lh x).mpr (.inl hx)))),
    down L (fun x hx => (allW x).mpr (.inl ((lh x).mpr (.inr hx)))),
    down P (fun x hx => (allW x).mpr (.inr ((pk x).mpr (.inl hx)))),
    fun q gq => down q (fun x hx =>
      (allW x).mpr (.inr ((pk x).mpr (.inr ((un x).mpr ⟨q,(g.proper _ gq).1,hx⟩)))))⟩

/-- The first open direction of homogeneity is local to the ground. -/
def GroundSound : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ R,
    Baire_d (pairs c.C) c.w R → Sound (M := c.M) c.w R

/-- The second direction must also supply the support coding. There is
no membership in j(Γ), no old measure sequence, and no comparison of
descent tests among the hypotheses of this representation problem. -/
def ExtensionRepresentation : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R : c.M.Domain),
    Baire_d (pairs c.C) c.w R →
    let E := extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J
    ∀ A, E.MemberSubset A (a.i.map (a.j R)) →
      UniversalBaire (M := E) (a.i.map (a.j c.w)) (a.i.map (a.j R)) A →
      ∀ T, Normalized c.C s.order s.generic a c.w R T A

theorem steel_of_systems (sound : GroundSound.{u}) (rep : ExtensionRepresentation.{u}) :
    WFSteel.{u} := by
  refine ⟨?_,full_reverse_wf⟩
  intro c wf s a R Γ real good
  exact steel_of_homogeneity c.C s.order s.generic c.omega c.woodin s.rank s.carrier a good
    (sound c wf R real) (fun A sub ub => enough c.C s.order s.generic s.carrier a
      (rep c wf s a R real A sub ub))

end UltimateL.Sealing.Measure
