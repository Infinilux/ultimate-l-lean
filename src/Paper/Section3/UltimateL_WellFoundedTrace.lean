import UltimateL_WellFoundedSealing

/-! # The trace after Theorem 3.4 for externally well-founded structures

The open inputs are Steel's converse on countable towers, the matching
Lévy collapse, and weak sealing. No additional cardinal assumption or
tower maximality is required. In particular, the original ground need
not itself be countable or have any external generic.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

structure WFComparison : Prop where
  steel : ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (w : Window c)
    (a : CountablePresentation c.C w.order w.generic) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      SteelInclusion c.C w.order w.generic a (w := c.w) R Γ
  matching : ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (w : Window c)
    (a : CountablePresentation c.C w.order w.generic) (r g : (extension_l c.M
      (ZFC.models_zf_l c.C) w.P w.U w.P w.J).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l
      (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order)
      (ZFC.models_zf_l c.C) w.generic))) (a.i.map (a.j c.w)) r →
    TopGamma (M := extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J)
      (a.i.map (a.j c.w)) r g → Nonempty (Match c w a.e r g)
  weak : ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (h : Collapse c)
    (u R Γ : (Collapse.extension c h).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (Collapse.zf c h))) u R →
      TopGamma (M := Collapse.extension c h) u R Γ → Trace R Γ

variable (c : Context.{u})
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "I" => pairs c.C

/-- Derive the trace for a countable model. This proof uses an actual
generic J; it invokes the matching input only for the ambient V[J] real
space and collection. -/
theorem countable_trace_wf (wf : WellFounded c.M.mem) (h : WFComparison.{u}) {R Γ : c.M.Domain}
    (real : Baire_d I c.w R) (good : TopGamma (M := c.M) c.w R Γ) :
    Trace R Γ := by
  have wd := c.woodin
  obtain ⟨w⟩ := window_exists c wd
  let a := actualTower c.C w.order w.generic c.omega wd w.rank w.carrier
  have el : Elementary a.j :=
    countable_elementary c.C w.order w.generic c.omega w.rank w.carrier a
  obtain ⟨enum,onto⟩ := c.count
  have max := CoveringInternal.countable_maximality_with_inaccessibles c.C wf enum onto c.high c.sc
    w.order w.generic c.omega w.rank w.carrier a
  obtain ⟨realJ,allJ⟩ := countable_sealing c.C w.order w.generic c.omega wd w.rank w.carrier a
    max real good (h.steel c wf w a R Γ real good)
  obtain ⟨m⟩ := h.matching c wf w a _ _ realJ allJ
  let L := Collapse.zf c m.h
  let ord := ct_order_l Z w.carrier w.order
  let zd := preserves_zf_l ord Z w.generic
  let cn := ft_models_zfc_l c.C c.omega w.rank (Ct_carrier_d.refines_l I w.carrier) w.order w.generic
  have shared := compare_ordinals Z ord w.generic L a.e a.ground m.l m.e m.f m.commute
  have weak := h.weak c wf m.h m.u m.RH m.ΓH m.realH m.gammaH
  exact pull_weak_sealing Z (ZFC.models_zf_l cn) zd L m.model a.j el a.i
    m.e m.f shared rfl m.reals m.collections weak

section Syntax
variable {M : Structure.{u}} (L : kpair_convention_l.Interpretation M)
set_predicate ProperAt / properAt_m (δ) in M using L satisfies properAt_sat_l :=
  ⟪supercompact_sat_l(δ) ∧
    ∀ α, Formula.satisfies_isOrdinal_iff(α) → ∃ β, α ∈ β ∧ woodin_sat_l(β)⟫
end Syntax

section Reflection
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "ZM" => ZFC.models_zf_l CM

/-- Replace the model with an elementary countable one containing the
four parameters. Both large-cardinal assumptions are transferred as
formulas, not as external well-foundedness predicates. External well-foundedness
is carried by the hull independently of them. -/
theorem theorem37_wf (wf : WellFounded M.mem) (externalInputs : WFComparison.{u}) {δ : M.Domain}
    (sc : SupercompactAt (pairs CM) δ) (pc : Wd_proper_d (pairs CM))
    {w R Γ : M.Domain} (real : Baire_d (pairs CM) w R)
    (good : TopGamma (M := M) w R Γ) : Trace R Γ := by
  let ρ : Env M 4 := ⟨fun i => [δ,w,R,Γ].get i,fun _ => w⟩
  obtain ⟨A,CA,wfA,cnt,η,tr⟩ := wf_env CM wf ρ
  have ext := (ZFC.models_zf_l CA).1
  have pair : SupercompactAt (pairs CA) (η.bound 0) ∧ Wd_proper_d (pairs CA) := by
    let φ : Formula 1 4 := properAt_m (.bound 0)
    exact ((properAt_sat_l (pairs CA) ext η (.bound 0)).mp
      ((tr φ (by simp -implicitDefEqProofs [φ])).mp
        ((properAt_sat_l (pairs CM) ZM.1 ρ (.bound 0)).mpr ⟨sc,pc⟩)))
  have rA : Baire_d (pairs CA) (η.bound 1) (η.bound 2) :=
    (baire_sat_l (pairs CA) ext η (.bound 1) (.bound 2)).mp
      ((tr _ (baire_m_freeClosed _ _ rfl rfl)).mp
        ((baire_sat_l (pairs CM) ZM.1 ρ (.bound 1) (.bound 2)).mpr real))
  have gA : TopGamma (M := A) (η.bound 1) (η.bound 2) (η.bound 3) :=
    (topGamma_sat_l ext η (.bound 1) (.bound 2) (.bound 3)).mp
      ((tr _ (topGamma_m_freeClosed _ _ _ rfl rfl rfl)).mp
        ((topGamma_sat_l ZM.1 ρ (.bound 1) (.bound 2) (.bound 3)).mpr good))
  let a : Context.{u} := ⟨A,CA,cnt,η.bound 1,η.bound 0,rA.1,pair.1,pair.2⟩
  have traceA := countable_trace_wf a wfA externalInputs rA gA
  have sat := (trace_sat_l (ZFC.models_zf_l CA) η (.bound 2) (.bound 3)).mpr traceA
  exact (trace_sat_l ZM ρ (.bound 2) (.bound 3)).mp
    ((tr _ (trace_m_freeClosed _ _ rfl rfl)).mpr sat)

end Reflection
end UltimateL.Sealing
