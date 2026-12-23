import UltimateL_WoodinGHMovingRoot
import UltimateL_WoodinGHTinyHit
import UltimateL_WoodinGHRudSupport

/-! Compare the two original moving sources at their literal common code r.
The other argument is one hereditarily finite graph entry, not either real.
It is fixed by both source supports and by every actual subsequent arrow. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private def digiEnv {N : Structure.{0}} (q p : N.Domain) : Env N 2 :=
  ⟨Fin.cases p (fun _ => q),fun _ => q⟩

noncomputable def ghMovingDigit : Formula 1 2 :=
  .existsE (.conj (decode.rename (Fin.cases 0 (fun _ => 2))) (.mem (.bound 1) .newest))

theorem gh_moving_digit_closed : ghMovingDigit.FreeClosed :=
  ⟨(Definitional.Formula.freeClosed_rename ..).mpr decode_closed,rfl,rfl⟩

private theorem digit_iff {N : Structure.{0}} (q p : N.Domain) :
    Formula.satisfies (digiEnv q p) ghMovingDigit ↔
      ∃ z, Formula.satisfies (digiEnv q z) decode ∧ N.mem p z := by
  simp only [ghMovingDigit,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_rename]
  refine exists_congr (fun z => and_congr ?_ Iff.rfl)
  have eq : Env.reindex ((digiEnv q p).push z) (Fin.cases 0 (fun _ => 2)) = digiEnv q z := by
    change (⟨_,_⟩ : Env N 2) = ⟨_,_⟩
    apply congrArg (fun b => (⟨b,fun _ => q⟩ : Env N 2))
    exact funext (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))
  exact eq ▸ Iff.rfl

variable {w r p x y B a C b R : M.Domain}
include Z in
theorem gh_moving_digit_reads (hw : M.IsOmega w) (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (wb : M.mem w B) (pb : M.mem p B) (hit : GhFixedHit (M:=M) B r x) :
    GhMovePoint (M:=M) ghMovingDigit B r p ↔ M.mem p x := by
  obtain ⟨qr,xt,yes⟩ := hit
  let pos : Nonempty {z // M.mem z B} := ⟨⟨p,pb⟩⟩
  let q' : (rt_model_l B pos).Domain := ⟨r,qr⟩
  let p' : (rt_model_l B pos).Domain := ⟨p,pb⟩
  constructor
  · rintro ⟨_,_,ok⟩
    obtain ⟨z,other,pz⟩ := (digit_iff q' p').mp ok
    have eq := gh_fixed_hit_unique Z hw tb rb wb ⟨qr,z.property,other⟩ ⟨qr,xt,yes⟩
    exact eq ▸ pz
  intro px
  exact ⟨qr,pb,(digit_iff q' p').mpr ⟨⟨x,xt⟩,yes,px⟩⟩

include Z in
private theorem digit_in_support {a n d : M.Domain} (ta : M.TransitiveSet a) (ra : Rd_closed_d a)
    (wa : M.mem w a) (nw : M.mem n w) (dw : M.mem d w) (pair : KPair_d M p n d) : M.mem p a := by
  apply gh_kpair_supported _ (ta w wa n nw) (ta w wa d dw) pair
  intro i j ia ja s k
  obtain ⟨o,oa,pr⟩ := gh_rud_pair Z ra i j ia ja
  exact (Z.1.eq_of_same_members o s (fun t => (pr t).trans (k t).symm)) ▸ oa

set_option maxHeartbeats 4200000 in
theorem gh_moving_digit_arrow (hw : M.IsOmega w) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (src : GhMovingAt Z (ghRichOriginal φ) w x r a B) (pa : M.mem p a)
    {d C' s h : M.Domain} (arrow : GhEchoArrow Z false w x a B r d C' s h) :
    Rd_entry_d p p h ∧
    (GhMovePoint (M:=M) ghMovingDigit B r p ↔ GhMovePoint (M:=M) ghMovingDigit C' s p) := by
  obtain ⟨_,_,_,tb,_,ab,_⟩ := gh_moving_frame Z hw φ src
  have srcHit := src.2.2.1.2.2.2.2.2
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have dstHit := gh_echo_image Z hw _ closed false src.1 tb ab arrow srcHit
  have rb := ((gh_move_with_rud Z (.conj decode φ) tb).mp srcHit).1
  have old := ((gh_move_pair_read φ).mp ((gh_move_with_rud Z (.conj decode φ) tb).mp srcHit).2).1
  obtain ⟨rc,ok⟩ := (gh_move_with_rud Z (.conj decode φ) arrow.1).mp dstHit
  have new := ((gh_move_pair_read φ).mp ok).1
  have wb := src.2.2.1.2.2.1
  have pb := tb a ab p pa
  have tc := arrow.1
  have bc := arrow.2.1
  exact ⟨arrow.2.2.2.2.2.2.2.2.2.2 p pa,
    (gh_moving_digit_reads Z hw tb rb wb pb old).trans
      (gh_moving_digit_reads Z hw tc rc (tc B bc w wb) (tc B bc p pb) new).symm⟩

set_option maxHeartbeats 4800000 in
theorem gh_moving_two_source_digit (real : Baire_d J w R) (xr : M.mem x R) (yr : M.mem y R)
    (φ : Formula 1 2) (cl : φ.FreeClosed) (first : GhMovingAt Z (ghRichOriginal φ) w x r a B)
    (second : GhMovingAt Z (ghRichOriginal φ) w y r b C) (ne : y ≠ x) :
    ∃ n d p, M.mem n w ∧ M.mem d w ∧ KPair_d M p n d ∧ M.mem p x ∧ ¬M.mem p y ∧
      M.mem p a ∧ M.mem p b ∧ GhMovePoint (M:=M) ghMovingDigit B r p ∧
      ¬GhMovePoint (M:=M) ghMovingDigit C r p ∧
      (∀ D N s h, GhEchoArrow Z false w x a B r D N s h →
        Rd_entry_d p p h ∧ GhMovePoint (M:=M) ghMovingDigit N s p) ∧
      (∀ D N s h, GhEchoArrow Z false w y b C r D N s h →
        Rd_entry_d p p h ∧ ¬GhMovePoint (M:=M) ghMovingDigit N s p) := by
  classical
  have fx := (real.2 x).mp xr
  have fy := (real.2 y).mp yr
  have bad : ∃ n d, M.mem n w ∧ M.mem d w ∧ Rd_entry_d n d x ∧ ¬Rd_entry_d n d y := by
    apply Classical.byContradiction
    intro none
    apply ne
    symm
    apply Fn0_d.ext_l Z.1 (fn0_of_function_l K fx) (fn0_of_function_l K fy)
    intro n nw
    obtain ⟨d,dw,nx⟩ := fx.2.2 n nw
    exact ⟨d,nx,Classical.byContradiction (fun ny => none ⟨n,d,nw,dw,nx,ny⟩)⟩
  obtain ⟨n,d,nw,dw,⟨p,pair,px⟩,ny⟩ := bad
  have py : ¬ M.mem p y := fun ok => ny ⟨p,pair,ok⟩
  obtain ⟨ta,ra,wa,tB,rB,aB,_,_,_,one⟩ := gh_moving_frame Z real.1 φ first
  obtain ⟨tb,rb,wb,tC,rC,bC,_,_,_,two⟩ := gh_moving_frame Z real.1 φ second
  have pa := digit_in_support Z ta ra wa nw dw pair
  have pb := digit_in_support Z tb rb wb nw dw pair
  have wB := tB a aB w wa
  have wC := tC b bC w wb
  have xyes := (gh_moving_digit_reads Z real.1 tB rB wB (tB a aB p pa)
    ((gh_cut_frames Z tB rB real.1 wB).mpr ⟨_,_,_,one⟩)).mpr px
  have yno : ¬ GhMovePoint (M:=M) ghMovingDigit C r p := fun ok => py
    ((gh_moving_digit_reads Z real.1 tC rC wC (tC b bC p pb)
      ((gh_cut_frames Z tC rC real.1 wC).mpr ⟨_,_,_,two⟩)).mp ok)
  refine ⟨n,d,p,nw,dw,pair,px,py,pa,pb,xyes,yno,?_,?_⟩
  · intro D N s h step
    obtain ⟨pp,row⟩ := gh_moving_digit_arrow Z real.1 φ cl first pa step
    exact ⟨pp,row.mp xyes⟩
  intro D N s h step
  obtain ⟨pp,row⟩ := gh_moving_digit_arrow Z real.1 φ cl second pb step
  exact ⟨pp,fun yes => yno (row.mpr yes)⟩

#print axioms gh_moving_digit_arrow
#print axioms gh_moving_two_source_digit
end UltimateL.Intro.RankMarker
