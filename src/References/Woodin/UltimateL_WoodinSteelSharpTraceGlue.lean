import UltimateL_WoodinSteelSharpTraceValues
/-! Set foundation on the outer definable set of bad collapse values. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (ι : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable {S : M.Domain} (rangeS : ∀ y, La_d (M:=M) S y ↔ ∃ x, ι.map x=y)
variable {κ : N.Domain} {U : M.Domain} (ultra : Maximal_d (ℳ:=M) (ι.map κ) U)
local_alias "u" => trace_filter W Z ι ultra
local_alias "P" => nu_pred_structure_l J u W

set_predicate TraceCorrect / traceCorrect_m (S κ U x) in M using K, Z.1 :=
  ⟪∀ f g y, TraceValue(S,κ,U,f,x) → TraceValue(S,κ,U,g,y) →
    (GhNuEq(U,f,g) ↔ GhEqual(x,y))⟫

theorem value_compare {s t : Nu_rep_m J κ} {x y : M.Domain}
    (good : TraceCorrect (M:=M) S (ι.map κ) U x)
    (a : TraceValue (M:=M) S (ι.map κ) U (ι.map s.graph) x)
    (b : TraceValue (M:=M) S (ι.map κ) U (ι.map t.graph) y) :
    nu_pred_class_l J u s = nu_pred_class_l J u t ↔ x=y :=
  (nu_pred_class_eq_l J u s t).trans ((trace_eq_atom W Z ι ultra s t).trans (good _ _ _ a b))

include rangeS in
theorem value_correct (ext : Extensional (P)) (a : M.Domain) :
    TraceCorrect (M:=M) S (ι.map κ) U a := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨V,tc⟩ := ZF.tc_exists_l I Z a
  let κₒ := ι.map κ
  obtainₛ B,read := ⟪x ∈ V | ¬ TraceCorrect(S,κₒ,U,x)⟫
  obtain ⟨x,xb,min⟩ := KP.mem_minimal_exists_d K ⟨a,(read a).mpr ⟨tc.2.1,bad⟩⟩
  obtain ⟨xv,fail⟩ := (read x).mp xb
  have ih z (zx : M.mem z x) : TraceCorrect (M:=M) S (ι.map κ) U z :=
    Classical.byContradiction fun h => min z ((read z).mpr ⟨tc.1 x xv z zx,h⟩) zx
  apply fail
  intro f g y h k
  obtain ⟨s,rfl⟩ := value_rep W Z ι rangeS h
  obtain ⟨t,rfl⟩ := value_rep W Z ι rangeS k
  refine (trace_eq_atom W Z ι ultra s t).symm.trans ((nu_pred_class_eq_l J u s t).symm.trans ?_)
  constructor
  · intro eq
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro zx
      obtain ⟨r,v,m⟩ := value_down W Z ι rangeS ultra h zx
      obtain ⟨u,e,w,wy,b⟩ := value_up W Z ι rangeS ultra k (eq ▸ m)
      exact ((value_compare W Z ι ultra (ih z zx) v b).mp e.symm).symm ▸ wy
    · intro zy
      obtain ⟨r,v,m⟩ := value_down W Z ι rangeS ultra k zy
      obtain ⟨u,e,w,wx,b⟩ := value_up W Z ι rangeS ultra h (eq.symm ▸ m)
      exact (value_compare W Z ι ultra (ih w wx) b v).mp e ▸ wx
  · rintro rfl
    apply ext.eq_of_same_members
    intro p
    constructor
    · intro ps
      obtain ⟨r,e,z,zx,v⟩ := value_up W Z ι rangeS ultra h ps
      obtain ⟨u,b,m⟩ := value_down W Z ι rangeS ultra k zx
      have eq := (value_compare W Z ι ultra (ih z zx) b v).mpr rfl
      exact (eq.trans e) ▸ m
    · intro pt
      obtain ⟨r,e,z,zx,v⟩ := value_up W Z ι rangeS ultra k pt
      obtain ⟨u,b,m⟩ := value_down W Z ι rangeS ultra h zx
      have eq := (value_compare W Z ι ultra (ih z zx) b v).mpr rfl
      exact (eq.trans e) ▸ m

end UltimateL.Intro.RankMarker.SteelCaseTwo
