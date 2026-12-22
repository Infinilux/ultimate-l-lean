import UltimateL_LevyCollapse
import UltimateL_Intro_WeakExtender

/-!
# Poveda §3.7 for arbitrary models, reduced to specific countable cases

The elementary reduction at the end avoids assuming that an arbitrary
model admits an external generic filter. The generic of the countable
tower is constructed here; obtaining the *matching* collapse is a
distinct obligation, not replaced with an arbitrary collapse generic.
The remaining set-theoretic inputs are the fields of `NativeInputs`.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

/-- An externally countable (not necessarily well-founded) ZFC model
with the two large-cardinal premises of §3.7. -/
structure Context where
  M : Structure.{u}
  C : M.Models ZFC
  count : ∃ e : Nat → M.Domain, Function.Surjective e
  w : M.Domain
  δ : M.Domain
  omega : M.IsOmega w
  sc : SupercompactAt (pairs C) δ
  pc : Wd_proper_d (pairs C)

variable (c : Context.{u})
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C

/-- Concrete internal condition set, order, and a genuine V-generic J. -/
structure Window (c : Context.{u}) where
  V : c.M.Domain
  rank : V_d (pairs c.C) c.δ V
  P : c.M.Domain
  U : c.M.Domain
  carrier : Ct_carrier_d (pairs c.C) c.w V P
  order : ∀ a b, Entry_d c.M a b U ↔
    c.M.mem a P ∧ c.M.mem b P ∧ Ft_le_d (M := c.M) a b
  J : c.M.Domain → Prop
  generic : Generic_d c.M P U P J

theorem window_exists (wd : Woodin_d I c.δ) : Nonempty (Window c) := by
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := wd
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  obtain ⟨P,U,carrier,order,ord,p,hp⟩ := ct_rank_exists_l c.C c.omega reg.isLimitOrdinal rank
  obtain ⟨enum,onto⟩ := c.count
  obtain ⟨J,g,_⟩ := internal_generic_l ord enum onto hp
    (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hp))
  exact ⟨⟨V,rank,P,U,carrier,order,J,g⟩⟩

variable (w : Window c)
local_alias "D" => extension_l c.M Z w.P w.U w.P w.J
local_alias "O" => ct_order_l Z w.carrier w.order
local_alias "ZD" => preserves_zf_l O Z w.generic
local_alias "N" => ft_structure_l Z w.order w.generic
local_alias "CN" => ft_models_zfc_l c.C c.omega w.rank
  (Ct_carrier_d.refines_l I w.carrier) w.order w.generic

/-- Data of an actual Col(ω,<δ) extension of the same ground. -/
structure Collapse (c : Context.{u}) where
  K : c.M.Domain
  P : c.M.Domain
  U : c.M.Domain
  levy : Levy (ZFC.models_zf_l c.C) c.w c.δ K P U
  H : c.M.Domain → Prop
  generic : Generic_d c.M P U P H

/-- Existence without any matching requirement. -/
theorem collapse_exists : Nonempty (Collapse c) := by
  obtain ⟨K,P,U,l⟩ := levy_exists Z c.w c.δ
  obtain ⟨enum,onto⟩ := c.count
  obtain ⟨H,g⟩ := Levy.generic Z c.omega l enum onto
  exact ⟨⟨K,P,U,l,H,g⟩⟩

noncomputable abbrev Collapse.extension (h : Collapse c) :=
  extension_l c.M Z h.P h.U h.P h.H

theorem Collapse.zf (h : Collapse c) : (Collapse.extension c h).Models ZF :=
  preserves_zf_l (Levy.poset Z h.levy) Z h.generic

/-- The matching conditions in the first line of the proof of 3.7.
Only old ordinals are required to commute. No powerset agreement,
Jensen-level agreement, or conclusion of the weak sealing theorem is
part of this structure. -/
structure Match (k : FullMap c.M D) (r g : D.Domain) where
  h : Collapse c
  outer : Structure.{u}
  model : outer.Models ZF
  e : FullMap D outer
  f : FullMap (Collapse.extension c h) outer
  l : FullMap c.M (Collapse.extension c h)
  checked : ∀ x, Gval_d c.M h.P h.U h.P h.H x (l.map x)
  commute : ∀ α, c.M.IsOrdinal α → e.map (k.map α) = f.map (l.map α)
  u : (Collapse.extension c h).Domain
  RH : (Collapse.extension c h).Domain
  ΓH : (Collapse.extension c h).Domain
  realH : Baire_d (kp_pair_l (ZF.modelsKP (Collapse.zf c h))) u RH
  gammaH : TopGamma (M := Collapse.extension c h) u RH ΓH
  reals : e.map r = f.map RH
  collections : e.map g = f.map ΓH

/-- Concrete residual obligations. The first two are instances of FMW;
the third bridges the ultrafilter presentation of supercompactness to
the Woodin bound used by the library. The other four are, respectively,
2.1 for the specific Π₂ code, Steel, the matching collapse, and Woodin
weak sealing. No field assumes a ground-model trace equality. -/
structure NativeInputs : Prop where
  groundFMW : ∀ c : Context.{u}, FMW (ZFC.models_zf_l c.C)
  genericFMW : GenericFMW.{u}
  woodin : ∀ c : Context.{u}, Woodin_d (pairs c.C) c.δ
  maximality : ∀ (c : Context.{u}) (w : Window c)
    (a : CountablePresentation c.C w.order w.generic),
    CountableMaximality c.C w.order w.generic c.omega w.rank w.carrier a
  steel : ∀ (c : Context.{u}) (w : Window c)
    (a : CountablePresentation c.C w.order w.generic) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      SteelInclusion c.C w.order w.generic a (w := c.w) R Γ
  matching : ∀ (c : Context.{u}) (w : Window c)
    (a : CountablePresentation c.C w.order w.generic) (r g : (extension_l c.M
      (ZFC.models_zf_l c.C) w.P w.U w.P w.J).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l
      (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order)
      (ZFC.models_zf_l c.C) w.generic))) (a.i.map (a.j c.w)) r →
    TopGamma (M := extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J)
      (a.i.map (a.j c.w)) r g → Nonempty (Match c w a.e r g)
  weak : ∀ (c : Context.{u}) (h : Collapse c)
    (u R Γ : (Collapse.extension c h).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (Collapse.zf c h))) u R →
      TopGamma (M := Collapse.extension c h) u R Γ → Trace R Γ

/-- Derive the trace for a countable model. This proof uses an actual
generic J; it invokes the matching input only for the ambient V[J] real
space and collection. -/
theorem countable_trace (h : NativeInputs.{u}) {R Γ : c.M.Domain}
    (real : Baire_d I c.w R) (good : TopGamma (M := c.M) c.w R Γ) :
    Trace R Γ := by
  have wd := h.woodin c
  obtain ⟨w⟩ := window_exists c wd
  let a := actualTower c.C w.order w.generic c.omega wd w.rank w.carrier
  have el : Elementary a.j :=
    countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  obtain ⟨realJ,allJ⟩ := countable_sealing c.C w.order w.generic c.omega wd w.rank w.carrier a
    (h.groundFMW c) h.genericFMW (h.maximality c w a) real good (h.steel c w a R Γ real good)
  obtain ⟨m⟩ := h.matching c w a _ _ realJ allJ
  let L := Collapse.zf c m.h
  let ord := ct_order_l Z w.carrier w.order
  let zd := preserves_zf_l ord Z w.generic
  let cn := ft_models_zfc_l c.C c.omega w.rank (Ct_carrier_d.refines_l I w.carrier) w.order w.generic
  have shared := compare_ordinals Z ord w.generic L a.e a.ground m.l m.e m.f m.commute
  have weak := h.weak c m.h m.u m.RH m.ΓH m.realH m.gammaH
  exact pull_weak_sealing Z (ZFC.models_zf_l cn) zd L m.model a.j el a.i
    m.e m.f shared rfl m.reals m.collections weak

section Reflection
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "ZM" => ZFC.models_zf_l CM

/-- Replace the model with an elementary countable one containing the
four parameters. Both large-cardinal assumptions are transferred as
formulas, not as external well-foundedness predicates. -/
theorem native_trace (externalInputs : NativeInputs.{u}) {δ : M.Domain}
    (sc : SupercompactAt (pairs CM) δ) (pc : Wd_proper_d (pairs CM))
    {w R Γ : M.Domain} (real : Baire_d (pairs CM) w R)
    (good : TopGamma (M := M) w R Γ) : Trace R Γ := by
  let ρ : Env M 4 := ⟨fun i => [δ,w,R,Γ].get i,fun _ => w⟩
  obtain ⟨A,ext,theories,η,tr,cnt⟩ := FirstOrderSemantics.countable_env_l M ZM.1 ρ
  have CA := (theories ZFC).mpr CM
  have sA : SupercompactAt (pairs CA) (η.bound 0) :=
    (supercompact_sat_l (pairs CA) ext η (.bound 0)).mp
      ((tr _ (supercompact_m_freeClosed _ rfl)).mp
        ((supercompact_sat_l (pairs CM) ZM.1 ρ (.bound 0)).mpr sc))
  have pA : Wd_proper_d (pairs CA) := by
    let T : YesMetaZFC.SetTheory.Theory := fun ψ => ψ = Axioms.woodin_proper
    have sent := (wd_proper_axiom_sat_l (pairs CM) ZM.1).mpr pc
    have m : M.Models T := ⟨ZM.1, by rintro _ rfl; exact sent⟩
    exact (wd_proper_axiom_sat_l (pairs CA) ext).mp (((theories T).mpr m).2 _ rfl)
  have rA : Baire_d (pairs CA) (η.bound 1) (η.bound 2) :=
    (baire_sat_l (pairs CA) ext η (.bound 1) (.bound 2)).mp
      ((tr _ (baire_m_freeClosed _ _ rfl rfl)).mp
        ((baire_sat_l (pairs CM) ZM.1 ρ (.bound 1) (.bound 2)).mpr real))
  have gA : TopGamma (M := A) (η.bound 1) (η.bound 2) (η.bound 3) :=
    (topGamma_sat_l ext η (.bound 1) (.bound 2) (.bound 3)).mp
      ((tr _ (topGamma_m_freeClosed _ _ _ rfl rfl rfl)).mp
        ((topGamma_sat_l ZM.1 ρ (.bound 1) (.bound 2) (.bound 3)).mpr good))
  let a : Context.{u} := ⟨A,CA,cnt,η.bound 1,η.bound 0,rA.1,sA,pA⟩
  have traceA := countable_trace a externalInputs rA gA
  have sat := (trace_sat_l (ZFC.models_zf_l CA) η (.bound 2) (.bound 3)).mpr traceA
  exact (trace_sat_l ZM ρ (.bound 2) (.bound 3)).mp
    ((tr _ (trace_m_freeClosed _ _ rfl rfl)).mpr sat)

end Reflection
end UltimateL.Sealing

