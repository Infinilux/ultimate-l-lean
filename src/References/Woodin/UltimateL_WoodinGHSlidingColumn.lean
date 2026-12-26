import UltimateL_WoodinGHSlidingTruth
import UltimateL_WoodinGHNestedReady
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}

set_predicate GhSlideCell / ghSlideCell_m (W C t y) in M :=
  ⟪∃ p, kpair0_sat_l(p,y,t) ∧ rd_entry0_sat_l(C,p,W)⟫

def GhSlideColumn {n : Nat} (U : M.Domain) (q : UnarySchema n) (W : M.Domain) : Prop :=
  ∀ C, M.mem C U → M.TransitiveSet C →
    ∀ (cn : Nonempty {x // M.mem x C}) t, M.mem t C →
      ∀ y : (rt_model_l C cn).Domain, GhSlideCell W C t y.val ↔
        ∃ v : Rt_env C n, Rt_tuple_d (fun i => (v i).val) t ∧ q.denote (rt_env_l cn Fin.castSucc v) y

theorem gh_slide_tuple_inside {n} {v : Fin (n+1) → M.Domain} (tr : M.TransitiveSet C)
    (tc : M.mem t C) (tuple : Rt_tuple_d v t) : ∀ i, M.mem (v i) C := by
  induction n generalizing t with
  | zero =>
    intro i
    have eq : i=0 := by omega
    exact eq.symm ▸ (show t = v 0 from tuple) ▸ tc
  | succ n ih =>
    obtain ⟨p,pair,tail⟩ := tuple
    have hit z (h : z = v 0 ∨ z = p) : M.mem z C := by
      obtain ⟨s,st,zs⟩ := (kpair_union_l M pair z).mpr h
      exact tr s (tr t tc s st) z zs
    exact Fin.cases (hit _ (.inl rfl)) (ih (hit _ (.inr rfl)) tail)

include Z in
set_option maxHeartbeats 2100000 in
theorem gh_slide_column {n} (q : UnarySchema n) (tu : M.TransitiveSet U)
    (un : Nonempty {x // M.mem x U}) : ∃ W, GhSlideColumn U q W := by
  obtain ⟨o,empty⟩ := KP.exists_empty K
  obtain ⟨j,sj⟩ := KP.exists_successor K o
  obtain ⟨X,jx⟩ := ja_value_exists_l U P₀ j
  have oo := KP.ordinal_of_transitive_l K
    (show M.TransitiveSet o from fun a h => (empty a h).elim) (fun a h => (empty a h).elim)
  obtain ⟨closed,ux⟩ := gh_nested_successor Z oo sj jx
  let ι : Fin (n+1) → Term (n+2) := fun i => .bound i.succ
  let φ := ghSlide_m q.code.erase (.bound 0) ι
  have cl : φ.FreeClosed := gh_slide_closed _ q.code.closed _ _ rfl (fun _ => rfl)
  obtain ⟨W,_,table⟩ := rt_formula_l K closed ux tu un (n:=n+2) φ cl Fin.castSucc
  refine ⟨W,?_⟩
  intro C cu tr cn t tc y
  let up : (rt_model_l C cn).Domain → (rt_model_l U un).Domain :=
    fun a => ⟨a.val,tu C cu a.val a.property⟩
  have exactCell (v : Rt_env C n) (tuple : Rt_tuple_d (fun i => (v i).val) t) :
      GhSlideCell W C t y.val ↔ q.denote (rt_env_l cn Fin.castSucc v) y := by
    let a : Rt_env U (n+2) := Fin.cases ⟨C,cu⟩ (Fin.cases (up y) (fun i => up (v i)))
    let ρ := rt_env_l un Fin.castSucc a
    let η := (rt_env_l cn Fin.castSucc v).push y
    have bind : ∀ i, (ι i).eval (image_env_l Subtype.val ρ) = (η.bound i).val :=
      Fin.cases rfl (fun _ => rfl)
    have sat : Formula.satisfies ρ φ ↔ q.denote (rt_env_l cn Fin.castSucc v) y :=
      (rt_model_delta_l tu un (gh_slide_delta ..) ρ).trans
        ((gh_slide_sat tr cn _ q.code.closed η _ (.bound 0) ι rfl bind).trans
          (UnarySchema.denote_iff q _ y).symm)
    constructor
    · rintro ⟨p,yp,l,lp,lw⟩
      obtain ⟨b,bt,ok⟩ := (table l).mp lw
      have eq := rt_env_inj_l bt (show Rt_tuple_d (fun i => (a i).val) l from ⟨p,lp,t,yp,tuple⟩)
      subst b
      exact sat.mp ok
    · intro yes
      obtain ⟨p,yp⟩ := J.total y.val t
      obtain ⟨l,lp⟩ := J.total C p
      exact ⟨p,yp,l,lp,(table l).mpr ⟨a,⟨p,lp,t,yp,tuple⟩,sat.mpr yes⟩⟩
  constructor
  · intro cell
    obtain ⟨p,yp,l,lp,lw⟩ := cell
    obtain ⟨a,⟨p',lp',t',yp',tail⟩,_⟩ := (table l).mp lw
    obtain ⟨_,rfl⟩ := kpair_injective_l M lp lp'
    obtain ⟨_,rfl⟩ := kpair_injective_l M yp yp'
    let v : Rt_env C n := fun i => ⟨(a i.succ.succ).val,gh_slide_tuple_inside tr tc tail i⟩
    exact ⟨v,tail,(exactCell v tail).mp ⟨p,yp,l,lp,lw⟩⟩
  · rintro ⟨v,tuple,ok⟩
    exact (exactCell v tuple).mpr ok

#print axioms gh_slide_column
end UltimateL.Intro.RankMarker
