import UltimateL_PrelimChartTransfer
import UltimateL_PrelimInternalForces
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {E : Structure.{u}} {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}}

variable (Z : M.Models ZF) (Y : N.Models ZF) (H : D.Models ZF)
    (j : M.Domain → N.Domain) (el : Pe_d (M:=M) (N:=N) j)
    (e : N.Domain → D.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, D.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    (sub : SubsetLift N D e)
    {P R z p b X T f : M.Domain} {t : Fin 10 → M.Domain}

include Z Y H el ei ef sub

section
omit Z el in
theorem internal_gname {A c γ : N.Domain}
    (h : Gname_d (e A) (e c) (e γ)) : Gname_d A c γ := by
  refine ⟨internal_name Y H e ei ef sub h.1, fun u r => ?_⟩
  exact (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Y)) H.1 u r γ).trans
    ((h.2 _ _).trans (and_congr (image_member_l e ei ef)
      (image_check_iff_l e ei ef Y H c r u).symm))

omit Z el in
theorem internal_pull_chart {A r w q d L S u : N.Domain}
    {v : Fin 10 → N.Domain} (O : Cond_order_d N A r w) (O' : Cond_order_d D (e A) (e r) (e w))
    (hq : N.mem q A) (ne : q ≠ w)
    (a : ForcedChart D (e A) (e r) (e w) (e q) (e d) (e L) (e S) (e u)
      (fun i => e (v i))) : ForcedChart N A r w q d L S u v := by
  have names : ∀ i, Name_d N A (v i) :=
    fun i => internal_name Y H e ei ef sub (a.names i)
  exact ⟨(image_member_l e ei ef).mp a.base,
    (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Y)) H.1 q d r).mpr a.below, names,
    (image_check_iff_l e ei ef Y H d L _).mpr a.rank, internal_gname Y H e ei ef sub a.generic,
    (image_check_iff_l e ei ef Y H d S _).mpr a.table,
    (image_check_iff_l e ei ef Y H d u _).mpr a.graph,
    (internal_bounded_force Y H e ei ef sub O O' chartCode_delta (chartEnv N v)
      (chart_names names) q hq ne).mpr a.force⟩

/-- First reflect across the full rank segment via Δ₀ absoluteness of
forcing. Then use the elementary inverse collapse, not a false claim
that all witnesses in the big universe lie in its range. -/
theorem internal_collapse_chart (O : Cond_order_d M P R z)
    (O' : Cond_order_d D (e (j P)) (e (j R)) (e (j z))) (hp : M.mem p P) (ne : p ≠ z)
    (a : ForcedChart D (e (j P)) (e (j R)) (e (j z)) (e (j p)) (e (j b))
      (e (j X)) (e (j T)) (e (j f)) (fun i => e (j (t i)))) :
    ForcedChart M P R z p b X T f t := by
  exact elementary_chart Z Y j el (internal_pull_chart Y H e ei ef sub
    (elementary_order Z Y j el O) O' ((elementary_mem el).mpr hp)
    (fun eq => ne (el.injective_l Z.1 Y.1 eq)) a)
end

section
variable {B s V : M.Domain}

omit Z el in
theorem internal_pull_rejection {A T u q a x : N.Domain}
    (O : Cond_order_d N A T u) (O' : Cond_order_d D (e A) (e T) (e u))
    (φ : Delta0BinarySchema 1) (ha : Name_d D (e A) (e a))
    (hx : Name_d D (e A) (e x)) (hq : N.mem q A) (hne : q ≠ u)
    (f : Rejects D (e A) (e T) (e u) (e q) φ (e a) (e x)) :
    Name_d N A a ∧ Name_d N A x ∧ Rejects N A T u q φ a x := by
  have an := internal_name Y H e ei ef sub ha
  have xn := internal_name Y H e ei ef sub hx
  have names : ∀ t : Term 2, Name_d N A (t.eval (argumentPair N a x)) :=
    name_push (ρ:=⟨fun _ => a,fun _ => a⟩) (fun t => by cases t <;> exact an) xn
  refine ⟨an,xn,internal_all_down Y H e ei ef sub O O' (.neg φ.delta0)
    (argumentPair N a x) names hq hne ?_⟩
  unfold argumentPair
  rw [image_env_push_l]
  exact f

theorem internal_collapse_rejection
    (O : Cond_order_d M B R z) (O' : Cond_order_d D (e (j B)) (e (j R)) (e (j z)))
    (hp : M.mem p B) (hn : p ≠ z)
    (φ : Delta0BinarySchema 1) (hs : Name_d D (e (j B)) (e (j s)))
    {w : D.Domain} (wv : D.mem w (e (j V))) (hw : Name_d D (e (j B)) w)
    (f : Rejects D (e (j B)) (e (j R)) (e (j z)) (e (j p)) φ (e (j s)) w) :
    Name_d M B s ∧ ∃ t, M.mem t V ∧ Name_d M B t ∧ Rejects M B R z p φ s t := by
  obtain ⟨y,hy,rfl⟩ := (ef (j V) w).mp wv
  obtain ⟨n,m,r⟩ := internal_pull_rejection Y H e ei ef sub
    (elementary_order Z Y j el O) O' φ hs hw ((elementary_mem el).mpr hp)
    (fun h => hn (el.injective_l Z.1 Y.1 h)) f
  exact ⟨(elementary_name Z Y j el).mpr n,
    (elementary_rejection Z Y j el φ).mpr ⟨y,hy,m,r⟩⟩

/-- Extract the offending name inside the collapsed ground, with
all the hypotheses required by the low-name contradiction. Only
the *parameter* name needs a specified preimage under j. -/
theorem internal_negative_witness
    (O : Cond_order_d M B R z) (O' : Cond_order_d D (e (j B)) (e (j R)) (e (j z)))
    {G} (gen : Generic_d M B R z G) (gp : G p)
    (φ : Delta0BinarySchema 1) {a : (extension_l M Z B R z G).Domain}
    (sa : Qval_d M B R z G s a)
    {w : D.Domain} (wv : D.mem w (e (j V))) (hw : Name_d D (e (j B)) w)
    (f : Rejects D (e (j B)) (e (j R)) (e (j z)) (e (j p)) φ (e (j s)) w) :
    ∃ t, D.mem (e (j t)) (e (j V)) ∧
      ∃ x : (extension_l M Z B R z G).Domain, Qval_d M B R z G t x ∧
        ∀ y, ¬ Formula.satisfies ((argumentPair (extension_l M Z B R z G) a x).push y)
          φ.code.erase := by
  have n := full_name Y H e ei ef ((elementary_name Z Y j el).mp (qval_name_l sa))
  obtain ⟨_,t,tv,nt,force⟩ := internal_collapse_rejection Z Y H j el e ei ef
    sub O O' (gen.proper p gp).1 (gen.proper p gp).2 φ n wv hw f
  obtain ⟨x,tx⟩ := name_value_l (R:=R) (z:=z) (U:=G) nt
  exact ⟨t,(image_member_l e ei ef).mpr ((elementary_mem el).mpr tv),
    x,tx,rejected_generic Z O gen φ sa tx gp force⟩

end
end UltimateL.Prelim
