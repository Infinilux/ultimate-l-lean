import UltimateL_WoodinGHMartinProjectionScores
import UltimateL_WoodinGHMartinBallotRuns
import UltimateL_WoodinGHMartinStemTransport

/-! Lift the old causal ballot response on tails to full strategy
codes without using lookahead. The old input tail is stripped from
the full input itself, also on cylinders other than the fixed center. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e k l D D' Q H π f : M.Domain}

set_predicate GhMSProjectionTurn / ghMSProjectionTurn_m (w R k f x φ) in M using Z :=
  ⟪∃ u ∈ R, ∃ v ∈ R, GhMSPaste(w,k,x,u,x) ∧ rd_entry0_sat_l(u,v,f) ∧ GhMSPaste(w,k,x,v,φ)⟫

set_predicate GhMSProjectionFull / ghMSProjectionFull_m (w R e k π f x y) in M using Z :=
  ⟪∃ φ ∈ R, GhMSProjectionTurn(w,R,k,f,x,φ) ∧
    ∀ t i d, rd_entry0_sat_l(t,i,e) → (rd_entry0_sat_l(i,d,y) ↔ GhMSProjectionLabel(w,π,e,x,φ,t,d))⟫

private theorem early {s n x u : M.Domain} (real : Baire_d J w R)
    (nw : M.mem n w) (p : GhMSPaste Z w n s u x) : GhAgree (M:=M) n s x := by
  intro i inn a
  have iw := real.1.transitive K n nw i inn
  refine ⟨fun h => (p i iw a).mpr (.inl ⟨inn,h⟩),fun h => ?_⟩
  rcases (p i iw a).mp h with t|⟨j,jw,add,_⟩
  · exact t.2
  · rcases ZF.ordinalAddition_left_eq_or_mem Z J ((real.1.isOrdinal K).mem jw) add with eq|lt
    · exact (KP.mem_irrefl_d K i (eq ▸ inn)).elim
    · exact (KP.mem_irrefl_d K n (((real.1.isOrdinal K).mem nw).transitive i inn n lt)).elim

private theorem turn_eq {x p q : M.Domain} (real : Baire_d J w R) (kw : M.mem k w)
    (func : Fn0_d R R f) (pr : M.mem p R) (qr : M.mem q R)
    (one : GhMSProjectionTurn Z w R k f x p) (two : GhMSProjectionTurn Z w R k f x q) : p=q := by
  obtain ⟨u,ur,v,_,ux,uv,vp⟩ := one
  obtain ⟨u',ur',v',_,ux',uv',vp'⟩ := two
  obtain rfl := gh_martin_strip_unique Z real kw ur ur' ux ux'
  obtain rfl := (fn0_function_l K func).1.2 _ _ _ uv uv'
  exact gh_martin_paste_unique Z (fn0_of_function_l K ((real.2 _).mp pr))
    (fn0_of_function_l K ((real.2 _).mp qr)) vp vp'

private theorem turn_causal {x x' y y' t : M.Domain} (real : Baire_d J w R) (kw : M.mem k w)
    (reply : GhMSReplyMap (M:=M) w R f)
    (p : GhMSProjectionTurn Z w R k f x y) (q : GhMSProjectionTurn Z w R k f x' y')
    (tw : M.mem t w) (near : GhAgree (M:=M) t x x') : GhAgree (M:=M) t y y' := by
  obtain ⟨u,_,v,_,ux,uv,vy⟩ := p
  obtain ⟨u',_,v',_,ux',uv',vy'⟩ := q
  have ord := real.1.isOrdinal K
  intro i it d
  have small (ik : M.mem i k) :=
    (early Z real kw vy i ik d).symm.trans ((near i it d).trans (early Z real kw vy' i ik d))
  rcases ord.compare_eq_l Z.1 tw kw with eq|lt|kt
  · exact small (eq ▸ it)
  · exact small ((ord.mem kw).transitive t lt i it)
  obtain ⟨m,sum,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z J (ord.mem kw) (ord.mem tw) kt
  have mo : M.IsOrdinal m := sum.elim fun _ h => h.1.1.1
  have mw := (ZF.ordinalAddition_right_eq_or_mem Z J (ord.mem kw) mo sum).elim
    (fun e => e.symm ▸ tw) (fun mt => ord.transitive t tw m mt)
  have unear : GhAgree (M:=M) m u u' := by
    intro j jm b
    have jw := ord.transitive m mw j jm
    obtain ⟨a,add,_⟩ := ZF.ordinalAddition_existsUnique Z J k (ord.mem jw)
    have at' := (ZF.ordinalAddition_mem_iff Z J mo sum).mpr (.inr ⟨j,jm,add⟩)
    exact (gh_martin_paste_digit Z real kw ux jw add).symm.trans
      ((near a at' b).trans (gh_martin_paste_digit Z real kw ux' jw add))
  rcases (ZF.ordinalAddition_mem_iff Z J mo sum).mp it with ik|⟨j,jm,add⟩
  · exact small ik
  · have jw := ord.transitive m mw j jm
    have forward := reply.2 m u u' v v' mw uv uv' (fun j jm b => (unear j jm b).mp)
    have back := reply.2 m u' u v' v mw uv' uv (fun j jm b => (unear j jm b).mpr)
    exact (gh_martin_paste_digit Z real kw vy jw add).trans
      ((Iff.intro (forward j jm d) (back j jm d)).trans (gh_martin_paste_digit Z real kw vy' jw add).symm)

private theorem label_unique {x φ y y' : M.Domain} (real : Baire_d J w R)
    (enum : M.IsSetBijectionFromTo J e I w) (yr : M.mem y R) (yr' : M.mem y' R)
    (a : ∀ t i b, Rd_entry_d t i e → (Rd_entry_d i b y ↔ GhMSProjectionLabel (M:=M) w π e x φ t b))
    (c : ∀ t i b, Rd_entry_d t i e → (Rd_entry_d i b y' ↔ GhMSProjectionLabel (M:=M) w π e x φ t b)) : y=y' := by
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  apply Fn0_d.ext_l Z.1 yf (fn0_of_function_l K ((real.2 y').mp yr'))
  intro i iw
  obtain ⟨t,_,ti⟩ := enum.2 i iw
  obtain ⟨b,_,ib⟩ := yf.2.1 i iw
  exact ⟨b,ib,(c t i b ti).mpr ((a t i b ti).mp ib)⟩

set_option maxHeartbeats 2100000 in
theorem gh_martin_full_splice_reply (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (enum : M.IsSetBijectionFromTo J e I w) (mono : GhMSNumberMonotone (M:=M) w e)
    (data : GhMSNestedMap Z w R I e k l D D' Q H π) (kw : M.mem k w) (lw : M.mem l w)
    (reply : GhMSReplyMap (M:=M) w R f) :
    ∃ h, Fn0_d R R h ∧ (∀ x y, Rd_entry_d x y h ↔ M.mem x R ∧ M.mem y R ∧
      GhMSProjectionFull Z w R e k π f x y) ∧
      (∀ x y, Rd_entry_d x y h → GhAgree (M:=M) l x y) ∧
      ∀ j, M.mem j w → ∀ x y x' y', Rd_entry_d x y h → Rd_entry_d x' y' h →
        GhAgree (M:=M) j x x' → GhAgree (M:=M) j y y' := by
  have fn {x} (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  obtainₛ (point) h,hf,hr := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ GhMSProjectionFull(w,R,e,k,π,f,x,y)⟫ using J
  case total =>
    intro x xr
    obtain ⟨u,ur,ux⟩ := gh_martin_tail_of_stem Z real kw xr (σ:=x) (fun _ _ _ => Iff.rfl)
    obtain ⟨v,vr,uv⟩ := reply.1.2.1 u ur
    obtain ⟨φ,φr,vφ⟩ := gh_martin_paste_exists Z real kw (fn xr) (fn vr)
    obtain ⟨y,yf,_,lab,_,_⟩ := gh_martin_nested_splice Z real fs enum data lw (fn xr) (fn φr) (early Z real kw vφ)
    exact ⟨y,(real.2 y).mpr (fn0_function_l K yf),φ,φr,⟨u,ur,v,vr,ux,uv,vφ⟩,lab⟩
  case unique =>
    rintro x _ y y' ⟨yr,φ,φr,turn,lab⟩ ⟨yr',φ',φr',turn',lab'⟩
    obtain rfl := turn_eq Z real kw reply.1 φr φr' turn turn'
    exact label_unique Z real enum yr yr' lab lab'
  refine ⟨h,fn0_of_function_l K hf,hr,?_,?_⟩
  · intro x y xy
    obtain ⟨xr,yr,φ,φr,⟨u,ur,v,vr,_,_,vφ⟩,lab⟩ := (hr x y).mp xy
    obtain ⟨r,rf,stem,lab',_,_⟩ := gh_martin_nested_splice Z real fs enum data lw (fn xr) (fn φr) (early Z real kw vφ)
    exact label_unique Z real enum ((real.2 r).mpr (fn0_function_l K rf)) yr lab' lab ▸ stem
  · intro j jw x y x' y' xy xy' near
    obtain ⟨_,_,φ,_,turn,lab⟩ := (hr x y).mp xy
    obtain ⟨_,_,φ',_,turn',lab'⟩ := (hr x' y').mp xy'
    exact gh_martin_splice_causal Z real enum data mono jw near (turn_causal Z real kw reply turn turn' jw near) lab lab'

#print axioms gh_martin_full_splice_reply
end UltimateL.Intro.RankMarker
