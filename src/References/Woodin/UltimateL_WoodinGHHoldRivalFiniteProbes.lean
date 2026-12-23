import UltimateL_WoodinGHHoldRivalNewMember

/-! Take a finite target-side membership trace of an actual successful
write. The resulting test has an old representative even if the write
itself is outside the responding carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w A Y N h p p' s s' u u' v : M.Domain}

private def addFormula : Formula 1 3 :=
  .forallE (.iff (.mem .newest (.bound 1))
    (.disj (.mem .newest (.bound 2)) (Formula.extensionalEq .newest (.bound 3))))

private theorem add_closed : addFormula.FreeClosed :=
  ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩

include Z in
private theorem add_read {X : M.Domain} (tr : M.TransitiveSet X)
    (ne : Nonempty {z // M.mem z X}) (η : Env (rt_model_l X ne) 3) :
    Formula.satisfies η addFormula ↔
      ∀ z : (rt_model_l X ne).Domain, M.mem z.val (η.bound 0).val ↔
        M.mem z.val (η.bound 1).val ∨ z.val = (η.bound 2).val := by
  simp only [addFormula,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_disj_iff,
    Formula.satisfies_extensionalEq_iff_eq (rt_model_ext_l Z.1 tr ne)]
  apply forall_congr'
  intro t
  exact iff_congr Iff.rfl (or_congr Iff.rfl ⟨congrArg Subtype.val,Subtype.ext⟩)

private theorem add_image (hw : M.IsOmega w) (map : GhHullMap Z w N A Y h)
    (tn : M.TransitiveSet N) (pp : Rd_entry_d p p' h) (ss : Rd_entry_d s s' h)
    (uu : Rd_entry_d u u' h) (ins : ∀ z, M.mem z u ↔ M.mem z s ∨ z = p) :
    ∀ z, M.mem z u' ↔ M.mem z s' ∨ z = p' := by
  have fn := (gh_echo_elem_inj Z map.2.2.2.2).1
  let ug := fn.input_mem_of_pairMember uu
  let up := fn.output_mem_of_pairMember uu
  have sg := fn.input_mem_of_pairMember ss
  have sp := fn.output_mem_of_pairMember ss
  have pg := fn.input_mem_of_pairMember pp
  have px := fn.output_mem_of_pairMember pp
  let ny : Nonempty {z // M.mem z Y} := ⟨⟨p,pg⟩⟩
  let nn : Nonempty {z // M.mem z N} := ⟨⟨p',px⟩⟩
  let η : Env (rt_model_l Y ny) 3 := ⟨fun i => [⟨u,ug⟩,⟨s,sg⟩,⟨p,pg⟩].get i,fun _ => ⟨p,pg⟩⟩
  let ρ : Env (rt_model_l N nn) 3 := ⟨fun i => [⟨u',up⟩,⟨s',sp⟩,⟨p',px⟩].get i,fun _ => ⟨p',px⟩⟩
  have im := gh_hull_agree Z hw map ny nn addFormula add_closed η ρ
    (Fin.cases uu (Fin.cases ss (Fin.cases pp (fun k => k.elim0))))
  have small := (add_read Z tn nn ρ).mp (im.mp ((add_read Z map.1 ny η).mpr fun t => ins t.val))
  intro z
  by_cases zn : M.mem z N
  · exact small ⟨z,zn⟩
  · refine ⟨fun zu => (zn (tn u' up z zu)).elim,?_⟩
    rintro (zs|rfl)
    · exact (zn (tn s' sp z zs)).elim
    · exact (zn px).elim

theorem gh_echo_finite_probe_trace (hw : M.IsOmega w) (map : GhHullMap Z w N A Y h)
    (ry : Rd_closed_d Y) (tn : M.TransitiveSet N)
    {e : M.Domain} (zero : ∀ z, ¬M.mem z e) (ee : Rd_entry_d e e h)
    (probes : List (M.Domain × M.Domain))
    (named : ∀ p ∈ probes, Rd_entry_d p.1 p.2 h) (v : M.Domain) :
    ∃ s s', Rd_entry_d s s' h ∧ ∀ z, M.mem z s' ↔ z ∈ probes.map Prod.snd ∧ M.mem z v := by
  classical
  have fn := (gh_echo_elem_inj Z map.2.2.2.2).1
  induction probes with
  | nil => exact ⟨e,e,ee,fun z => iff_of_false (zero z) (by simp)⟩
  | cons p ps ih =>
    obtain ⟨s,s',ss,rd⟩ := ih (fun q m => named q (List.mem_cons_of_mem _ m))
    have pp := named p (List.mem_cons_self ..)
    by_cases hit : M.mem p.2 v
    · obtain ⟨u,uy,ins⟩ := rd_insert_closed_l K ry (fn.input_mem_of_pairMember ss) (fn.input_mem_of_pairMember pp)
      obtain ⟨u',_,uu⟩ := fn.2.2 u uy
      have image := add_image Z hw map tn pp ss uu ins
      refine ⟨u,u',uu,fun z => (image z).trans ?_⟩
      simp only [rd, List.map_cons,List.mem_cons]
      exact ⟨fun a => a.elim (fun h => ⟨Or.inr h.1,h.2⟩) (fun e => ⟨Or.inl e,e ▸ hit⟩),
        fun a => a.1.elim Or.inr (fun h => Or.inl ⟨h,a.2⟩)⟩
    · refine ⟨s,s',ss,fun z => (rd z).trans ?_⟩
      simp only [List.map_cons,List.mem_cons]
      exact ⟨fun a => ⟨Or.inr a.1,a.2⟩,
        fun a => ⟨a.1.resolve_left (fun e => hit (e ▸ a.2)),a.2⟩⟩


/-- A single fixed formula: a value in the indicated rank whose probe
intersection is exactly the mask. Neither the witness nor its predicate
occurs as a parameter in this test. -/
set_predicate GhFiniteProbeCell / ghFiniteProbeCell_m (W Q B t) in M :=
  ⟪t ∈ W ∧ ∀ z, z ∈ B ↔ z ∈ Q ∧ z ∈ t⟫

variable {C q y U W P Sx m F b i j T α x V E D z zv : M.Domain}

def GhProbeMismatch (U W P Sx m F i j h z v : M.Domain)
    (probes : List (M.Domain × M.Domain)) : Prop :=
    ∃ U' Q Q' s s', Rd_entry_d U U' h ∧ Rd_entry_d Q Q' h ∧ Rd_entry_d s s' h ∧
      (∀ a, M.mem a Q' ↔ a ∈ probes.map Prod.snd) ∧ M.MemberSubset s' v ∧
      GhFiniteProbeCell (M:=M) U Q s s ∧ GhFiniteProbeCell (M:=M) U' Q' s' s' ∧
      GhFiniteProbeCell (M:=M) W Q' s' v ∧
      ∀ t, Senv_update_d J z i s' t → ¬ Ssat_d J W Sx P F m j t

set_option maxHeartbeats 5100000 in
theorem gh_hold_rival_nonempty_probe_cell (hw : M.IsOmega w)
    (tt : M.TransitiveSet T) (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (tc : M.TransitiveSet C) (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (cY : M.mem C Y) (base : GhCutFrame Z C w q x α V E)
    (top : GhCutFrame Z T w q x α W P)
    (names : GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h) (step : GhEchoArrow Z true w y C Y q A N q h)
    (bz : Rd_entry_d b z h) (vw : M.mem v W)
    (upd : Senv_update_d J z i v zv) (yes : Ssat_d J W Sx P F m j zv)
    (probes : List (M.Domain × M.Domain)) (named : ∀ p ∈ probes, Rd_entry_d p.1 p.2 h) :
    GhProbeMismatch Z U W P Sx m F i j h z v probes := by
  have old := step
  obtain ⟨tn,_,_,_,_,elem,_,_,_,_,fix⟩ := old
  have map : GhHullMap Z w N C Y h := ⟨ty,gh_thin_small Z hw yh,ty C cY,fix,elem⟩
  have fn := (gh_echo_elem_inj Z elem).1
  obtain ⟨e,empty,ew⟩ := hw.1.1
  have ee := fix e (tc w (gh_hold_domain Z base).1 e ew)
  obtain ⟨Q,Q',qq,mask⟩ := gh_echo_finite_probe_trace Z hw map ry tn empty ee probes named N
  obtain ⟨s,s',ss,read⟩ := gh_echo_finite_probe_trace Z hw map ry tn empty ee probes named v
  have key (a) : M.mem a Q' ↔ a ∈ probes.map Prod.snd := by
    apply (mask a).trans
    refine ⟨And.left,fun as' => ⟨as',?_⟩⟩
    obtain ⟨p,ps,rfl⟩ := List.mem_map.mp as'
    exact fn.output_mem_of_pairMember (named p ps)
  have sv : M.MemberSubset s' v := fun a am => ((read a).mp am).2
  have sq : M.MemberSubset s' Q' := fun a am => (key a).mpr ((read a).mp am).1
  have sn := fn.output_mem_of_pairMember ss
  obtain ⟨_,_,wt,rank,_⟩ := gh_hold_domain Z top
  have sw := rank.subset_mem_l tt wt vw (inside s' (gh_hc_trans N nh s' sn)) sv
  obtain ⟨⟨U',uu,meet,_⟩,_⟩ := names N h z nh hh step bz v zv vw upd yes
  have su' := (meet s').mpr ⟨sw,sn⟩
  have el := elem
  obtain ⟨_,_,_,_,my,mn,em⟩ := el
  have su := (em.member_l J Z hw my mn ss uu).mpr su'
  have oldsub : M.MemberSubset s Q := by
    intro a ax
    obtain ⟨a',_,aa⟩ := fn.2.2 a (ty s (fn.input_mem_of_pairMember ss) a ax)
    exact (em.member_l J Z hw my mn aa qq).mpr (sq _ ((em.member_l J Z hw my mn aa ss).mp ax))
  refine ⟨U',Q,Q',s,s',uu,qq,ss,key,sv,
    ⟨su,fun a => ⟨fun ha => ⟨oldsub a ha,ha⟩,And.right⟩⟩,
    ⟨su',fun a => ⟨fun ha => ⟨sq a ha,ha⟩,And.right⟩⟩,
    ⟨vw,fun a => (read a).trans (and_congr_left fun _ => (key a).symm)⟩,?_⟩
  intro t update hit
  obtain ⟨⟨_,_,_,excluded⟩,_⟩ := names N h z nh hh step bz s' t sw update hit
  exact excluded s ss


/-- This is genuine local definability in either transitive carrier;
there is no external parameter for the successful write in the formula. -/
theorem gh_finite_probe_cell_absolute {X : M.Domain} (tr : M.TransitiveSet X)
    (n : Nonempty {a // M.mem a X}) (W Q s t : (rt_model_l X n).Domain) :
    GhFiniteProbeCell (M:=rt_model_l X n) W Q s t ↔ GhFiniteProbeCell (M:=M) W.val Q.val s.val t.val := by
  constructor
  · rintro ⟨tw,cell⟩
    refine ⟨tw,fun a => ⟨fun aS => (cell ⟨a,tr s.val s.property a aS⟩).mp aS,?_⟩⟩
    rintro ⟨aQ,at'⟩
    exact (cell ⟨a,tr Q.val Q.property a aQ⟩).mpr ⟨aQ,at'⟩
  · rintro ⟨tw,cell⟩
    exact ⟨tw,fun a => cell a.val⟩

variable {R θ I f g₀ L : M.Domain} (φ : Formula 1 2) (cl : φ.FreeClosed)
variable (gap : GhIndexedGap Z w R θ I x f g₀) (wide : GhThinWide Z w R x)

include gap wide cl in
set_option maxHeartbeats 6100000 in
theorem gh_hold_rival_cofinal_probe_cells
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
        ∀ probes : List (M.Domain × M.Domain), (∀ p ∈ probes, Rd_entry_d p.1 p.2 h) →
          GhProbeMismatch Z U W P Sx m F i j h z v probes := by
  obtain ⟨H,y,Y,U,D,W,P,m,F,k,g,cy,Sy,Hy,cx,Sx,Hx,r,b,d,i,j,A,hc,yr,out,non,yh,ty,ry,cY,
    rival,pass,top,tape,tab,table,rm,bd,rd,op,iw,jr,neg,ah,cut,escape,names⟩ :=
    gh_hold_rival_new_names_competition Z φ cl gap wide oq qh tt rt inside root test ch tc rc base small
  refine ⟨y,Y,U,D,W,P,m,F,r,b,d,i,j,A,Sx,Sy,yr,out,non,rival,top,rm,bd,rd,op,jr,neg,?_⟩
  intro a ah
  obtain ⟨N,h,z,nh,hh,an,step,bz,zp,pos,v,z',vw,upd,yes⟩ := escape a ((hc a).mpr ah)
  exact ⟨N,h,z,v,z',nh,hh,an,step,bz,zp,pos,vw,upd,yes,fun probes named =>
    gh_hold_rival_nonempty_probe_cell Z gap.real.1 tt inside tc yh ty ry cY base top names
      nh hh step bz vw upd yes probes named⟩

#print axioms gh_echo_finite_probe_trace
#print axioms gh_finite_probe_cell_absolute
#print axioms gh_hold_rival_nonempty_probe_cell
#print axioms gh_hold_rival_cofinal_probe_cells
end UltimateL.Intro.RankMarker

