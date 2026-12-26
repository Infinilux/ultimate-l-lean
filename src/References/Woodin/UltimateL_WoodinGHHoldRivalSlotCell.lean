import UltimateL_WoodinGHHoldRivalFiniteProbes
import UltimateL_WoodinGHSectionCounterpoint

/-! On an internally finite set of slots the canonical positive mask is
named by the rival map even when the actual successful write is not in
the responding carrier. This concerns a∈v, not v∈a or equality. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

section
variable (ext : Extensional M)
set_predicate GhSlotValueImage / ghSlotValueImage_m (I G S) in M using ext :=
  ⟪∀ a, a ∈ S ↔ ∃ i ∈ I, rd_entry0_sat_l(i,a,G)⟫
end

include Z in
private theorem slot_image_absolute {X : M.Domain} (tr : M.TransitiveSet X)
    (n : Nonempty {a // M.mem a X}) (I G S : (rt_model_l X n).Domain) :
    GhSlotValueImage (M:=rt_model_l X n) I G S ↔ GhSlotValueImage (M:=M) I.val G.val S.val := by
  constructor
  · intro local' a
    constructor
    · intro am
      obtain ⟨i,ii,ia⟩ := (local' ⟨a,tr S.val S.property a am⟩).mp am
      exact ⟨i.val,ii,(rt_entry_l tr n Z.1 _ _ _).mp ia⟩
    · rintro ⟨i,ii,ia⟩
      obtain ⟨iy,ay⟩ := rd_entry_transitive_l tr G.property ia
      exact (local' ⟨a,ay⟩).mpr ⟨⟨i,iy⟩,ii,(rt_entry_l tr n Z.1 _ _ _).mpr ia⟩
  · intro ambient a
    constructor
    · intro am
      obtain ⟨i,ii,ia⟩ := (ambient a.val).mp am
      exact ⟨⟨i,tr I.val I.property i ii⟩,ii,(rt_entry_l tr n Z.1 _ _ _).mpr ia⟩
    · rintro ⟨i,ii,ia⟩
      exact (ambient a.val).mpr ⟨i.val,ii,(rt_entry_l tr n Z.1 _ _ _).mp ia⟩

variable {w C Y N h L I b z W : M.Domain}

private theorem slot_image_name (tn : M.TransitiveSet N) (el : GhEchoElem Z w Y N h)
    (ll : Rd_entry_d L I h) (bz : Rd_entry_d b z h) {S : M.Domain} (sn : M.mem S N)
    (rep : GhSlotValueImage (M:=M) I z S) : GhEchoNamed (M:=M) Y N h S := by
  have fn := (gh_echo_elem_inj Z el).1
  let ny : Nonempty {a // M.mem a Y} := ⟨⟨b,fn.input_mem_of_pairMember bz⟩⟩
  let nn : Nonempty {a // M.mem a N} := ⟨⟨S,sn⟩⟩
  let η : Env (rt_model_l Y ny) 2 := (ja_env_l (M:=rt_model_l Y ny) ⟨b,fn.input_mem_of_pairMember bz⟩).push
    ⟨L,fn.input_mem_of_pairMember ll⟩
  let ρ : Env (rt_model_l N nn) 2 := (ja_env_l (M:=rt_model_l N nn) ⟨z,fn.output_mem_of_pairMember bz⟩).push
    ⟨I,fn.output_mem_of_pairMember ll⟩
  let φ : Formula 1 3 := ghSlotValueImage_m (.bound 1) (.bound 2) .newest
  have read (t : (rt_model_l N nn).Domain) :
      Formula.satisfies (ρ.push t) φ ↔ GhSlotValueImage (M:=M) I z t.val :=
    (ghSlotValueImage_sat_l (rt_model_ext_l Z.1 tn nn) (ρ.push t) (.bound 1) (.bound 2) .newest).trans
      (slot_image_absolute Z tn nn _ _ t)
  refine ⟨ny,nn,2,φ,ghSlotValueImage_m_freeClosed _ _ _ rfl rfl rfl,η,ρ,
    Fin.cases ll (Fin.cases bz (fun k => k.elim0)),sn,(read ⟨S,sn⟩).mpr rep,?_⟩
  intro t test
  exact Z.1.eq_of_same_members _ _ fun a => ((read t).mp test a).trans (rep a).symm

private theorem copied_finite_slot_image (hw : M.IsOmega w) (map : GhHullMap Z w N C Y h)
    (tn : M.TransitiveSet N) (rn : Rd_closed_d N) (wn : M.mem w N)
    (ll : Rd_entry_d L I h) (bz : Rd_entry_d b z h) (fn : M.IsSetFunctionFromTo J z w W)
    (fin : Finite_d J w I) (sub : M.MemberSubset I w) :
    ∃ S S', Rd_entry_d S S' h ∧ GhSlotValueImage (M:=M) I z S' := by
  obtainₛ S,read,G,funG,inc := ⟪l ∈ I ↦ a | rd_entry0_sat_l(l,a,z)⟫ using J
  case total =>
    intro l li
    obtain ⟨a,_,la⟩ := fn.2.2 l (sub l li)
    exact ⟨a,la⟩
  case unique => exact fun l _ a c la lc => fn.1.2 l a c la lc
  have fs := ZF.finite_image_l J Z hw fin funG (fun a ha => by
    obtain ⟨l,li,la⟩ := (read a).mp ha
    exact ⟨l,li,(inc l a).mpr ⟨li,la⟩⟩)
  have el := map.2.2.2.2
  have zn := (gh_echo_elem_inj Z el).1.output_mem_of_pairMember bz
  have sn := rd_finite_mem_l Z hw rn wn fs (fun a am => by
    obtain ⟨_,_,la⟩ := (read a).mp am
    exact (rd_entry_transitive_l tn zn la).2)
  have named := slot_image_name Z tn el ll bz sn read
  apply Classical.byContradiction
  intro no
  have fresh : GhEchoNewMember (M:=M) N h b z S := ⟨z,bz,
    fun t => ⟨fun tz => ⟨tz,tn z zn t tz⟩,And.left⟩,
    fun t ts => no ⟨t,S,ts,read⟩⟩
  exact gh_echo_new_member_not_named Z hw map fresh named


def GhSlotDownMatch (I z v t : M.Domain) : Prop :=
  ∀ l, M.mem l I → ∀ a, Rd_entry_d l a z → (M.mem a t ↔ M.mem a v)

variable {A U P Sx m F i j T α x V E D y q bk cx Hx v zv : M.Domain}

def GhInternalSlotCounterpoint (U W P Sx m F z i j h N I v : M.Domain) : Prop :=
  ∃ U' Q Q' B B' K₀, Rd_entry_d U U' h ∧ Rd_entry_d Q Q' h ∧ Rd_entry_d B B' h ∧
    M.MemberSubset K₀ I ∧ Rd_entry_d K₀ K₀ h ∧
    GhSlotValueImage (M:=M) I z Q' ∧ GhSlotValueImage (M:=M) K₀ z B' ∧
    GhFiniteProbeCell (M:=M) U Q B B ∧ GhFiniteProbeCell (M:=M) U' Q' B' B' ∧
    GhFiniteProbeCell (M:=M) W Q' B' v ∧ GhSlotDownMatch (M:=M) I z v B' ∧
    GhSectionFailure Z N h U W P Sx m F z i j (fun t => t = B' ∧ GhSlotDownMatch (M:=M) I z v t)

set_option maxHeartbeats 5600000 in
theorem gh_hold_rival_internal_slot_cell (hw : M.IsOmega w)
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T) (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (yh : Kh_counted_d w Y)
    (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (cY : M.mem C Y)
    (base : GhCutFrame Z C w q x α V E) (rival : GhCutFrame Z Y w q y α U D)
    (topFrame : GhCutFrame Z T w q x α W P) (top : GhHoldTable Z T w W P m F cx Sx Hx)
    (names : GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h) (step : GhEchoArrow Z true w y C Y q A N q h)
    (bz : Rd_entry_d b z h) (zp : M.mem z P) (iw : M.mem i w) (vw : M.mem v W)
    (upd : Senv_update_d J z i v zv) (yes : Ssat_d J W Sx P F m j zv)
    (fin : Finite_d J w I) (sub : M.MemberSubset I w) :
    GhInternalSlotCounterpoint Z U W P Sx m F z i j h N I v := by
  have old := step
  obtain ⟨tn,_,_,_,_,el,_,_,ww,_,keep⟩ := old
  have map : GhHullMap Z w N C Y h := ⟨ty,gh_thin_small Z hw yh,ty C cY,keep,el⟩
  have fn := (gh_echo_elem_inj Z el).1
  obtain ⟨wy,_,_,_,_⟩ := gh_hold_domain Z rival
  let φ : Formula 1 2 := .conj ghMoveRud decode
  have cl : φ.FreeClosed := ⟨gh_move_rud_closed,decode_closed⟩
  have hit := (gh_cut_frames Z ty ry hw wy).mpr ⟨α,U,D,rival⟩
  have pass := (gh_move_with_rud Z decode ty).mpr ⟨ry,hit⟩
  have rn := ((gh_move_with_rud Z decode tn).mp (gh_echo_image Z hw _ cl true yh ty cY step pass)).1
  have wc := (gh_hold_domain Z base).1
  have wn := fn.output_mem_of_pairMember ww
  obtain ⟨wt,wt',sp,_,_,_⟩ := gh_hold_contents Z top
  have stable := gh_move_stable Z tt rt wt wt' sp
  have go := (stable z zp).1
  obtain ⟨p,_,_,pi,_,_,bits⟩ := gh_section_masks Z go I v
  have inc (l) (li : M.mem l I) := tc w wc l (sub l li)
  have hold := keep I (rd_finite_mem_l Z hw rc wc fin inc)
  have pf := ZF.finite_subset_l J Z fin pi
  have hp := keep p (rd_finite_mem_l Z hw rc wc pf (fun l lp => inc l (pi l lp)))
  obtain ⟨Q,Q',qq,mask⟩ := copied_finite_slot_image Z hw map tn rn wn hold bz go fin sub
  obtain ⟨B,B',bb,read⟩ := copied_finite_slot_image Z hw map tn rn wn hp bz go pf (fun l lp => sub l (pi l lp))
  have law (a) : M.mem a B' ↔ M.mem a Q' ∧ M.mem a v := by
    constructor
    · intro ab
      obtain ⟨l,lp,la⟩ := (read a).mp ab
      exact ⟨(mask a).mpr ⟨l,pi l lp,la⟩,((bits l (pi l lp) a la).1).mp lp⟩
    · rintro ⟨qa,av⟩
      obtain ⟨l,li,la⟩ := (mask a).mp qa
      exact (read a).mpr ⟨l,((bits l li a la).1).mpr av,la⟩
  have bn := fn.output_mem_of_pairMember bb
  have rank := (gh_hold_domain Z topFrame).2.2.2.1
  have bw := rank.subset_mem_l tt wt' vw (inside B' (gh_hc_trans N nh B' bn)) (fun a ab => ((law a).mp ab).2)
  obtain ⟨⟨U',uu,meet,_⟩,_⟩ := names N h z nh hh step bz v zv vw upd yes
  have bw' := (meet B').mpr ⟨bw,bn⟩
  obtain ⟨_,_,_,_,my,mn,em⟩ := el
  have bu := (em.member_l J Z hw my mn bb uu).mpr bw'
  have oldsub : M.MemberSubset B Q := by
    intro a ab
    obtain ⟨a',_,aa⟩ := fn.2.2 a (ty B (fn.input_mem_of_pairMember bb) a ab)
    exact (em.member_l J Z hw my mn aa qq).mpr (((law a').mp ((em.member_l J Z hw my mn aa bb).mp ab)).1)
  have same : GhSlotDownMatch (M:=M) I z v B' := fun l li a la =>
    (law a).trans (and_iff_right ((mask a).mpr ⟨l,li,la⟩))
  obtain ⟨b',up,_⟩ := senv_update_exists_l J Z go iw bw
  refine ⟨U',Q,Q',B,B',p,uu,qq,bb,pi,hp,mask,read,
    ⟨bu,fun a => ⟨fun ab => ⟨oldsub a ab,ab⟩,And.right⟩⟩,
    ⟨bw',fun a => ⟨fun ab => ⟨((law a).mp ab).1,ab⟩,And.right⟩⟩,
    ⟨vw,law⟩,same,B,B',b',bu,bb,bw,bn,⟨rfl,same⟩,(stable z zp).2 i iw B' bw b' up,up,?_⟩
  intro t put success
  obtain ⟨⟨_,_,_,excluded⟩,_⟩ := names N h z nh hh step bz B' t bw put success
  exact excluded B bb

variable {R θ maskI f g₀ : M.Domain} (φ : Formula 1 2) (cl : φ.FreeClosed)
variable (gap : GhIndexedGap Z w R θ maskI x f g₀) (wide : GhThinWide Z w R x)

include gap wide cl in
set_option maxHeartbeats 6100000 in
theorem gh_hold_rival_cofinal_slot_cells
    (oq : M.IsOrdinal q) (qh : Kh_counted_d w q) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (ch : Kh_counted_d w C) (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (base : GhCutFrame Z C w q x α V E) (small : M.CardinalLessOrEqual J L w) :
    ∃ y Y U D W P m F r b d i j A Sx Sy, M.mem y R ∧ ¬M.mem y L ∧ ¬Od_d y ∧
      GhCutFrame Z Y w q y α U D ∧ GhCutFrame Z T w q x α W P ∧
      M.mem r m ∧ M.mem b D ∧ Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧ M.mem j r ∧
      ¬Ssat_d J U Sy D F m r b ∧
      ∀ a, Kh_counted_d w a → ∃ N h z v z', Kh_counted_d w N ∧ Kh_counted_d w h ∧ M.mem a N ∧
        GhEchoArrow Z true w y C Y q A N q h ∧ Rd_entry_d b z h ∧ M.mem z P ∧
        Ssat_d J W Sx P F m r z ∧ M.mem v W ∧ Senv_update_d J z i v z' ∧
        Ssat_d J W Sx P F m j z' ∧
        ∀ I, Finite_d J w I → M.MemberSubset I w →
          GhInternalSlotCounterpoint Z U W P Sx m F z i j h N I v := by
  obtain ⟨H,y,Y,U,D,W,P,m,F,k,g,cy,Sy,Hy,cx,Sx,Hx,r,b,d,i,j,A,hc,yr,out,non,yh,ty,ry,cY,
    rival,pass,top,tape,tab,table,rm,bd,rd,op,iw,jr,neg,ah,cut,escape,names⟩ :=
    gh_hold_rival_new_names_competition Z φ cl gap wide oq qh tt rt inside root test ch tc rc base small
  refine ⟨y,Y,U,D,W,P,m,F,r,b,d,i,j,A,Sx,Sy,yr,out,non,rival,top,rm,bd,rd,op,jr,neg,?_⟩
  intro a ah
  obtain ⟨N,h,z,nh,hh,an,step,bz,zp,pos,v,z',vw,upd,yes⟩ := escape a ((hc a).mpr ah)
  exact ⟨N,h,z,v,z',nh,hh,an,step,bz,zp,pos,vw,upd,yes,fun _ fin sub =>
    gh_hold_rival_internal_slot_cell Z gap.real.1 tt rt inside tc rc yh ty ry cY base rival top table names
      nh hh step bz zp iw vw upd yes fin sub⟩

#print axioms gh_hold_rival_internal_slot_cell
#print axioms gh_hold_rival_cofinal_slot_cells
end UltimateL.Intro.RankMarker

