import UltimateL_WoodinGHHoldRivalUniform

/-! At the uniform existential departure, a successful true witness is
outside the entire elementary rival image. If it lies in the responding
carrier, it is a genuinely new member of the image of the old rank. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w C Y q y U D W P Sx m F b i j A T x α V E N h z v z' : M.Domain}

def GhEchoNewMember (N h U W v : M.Domain) : Prop :=
  ∃ W', Rd_entry_d U W' h ∧ (∀ t, M.mem t W' ↔ M.mem t W ∧ M.mem t N) ∧
    (∀ t, ¬ Rd_entry_d t v h)

set_option maxHeartbeats 3600000 in
theorem gh_hold_rival_new_member
    (hw : M.IsOmega w) (tt : M.TransitiveSet T) (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (yh : Kh_counted_d w Y)
    (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y) (cY : M.mem C Y)
    (base : GhCutFrame Z C w q x α V E) (rival : GhCutFrame Z Y w q y α U D)
    (top : GhCutFrame Z T w q x α W P)
    (out : GhHoldRivalOutside Z w C Y q y U W P Sx m F b i j A)
    (nh : Kh_counted_d w N) (hh : Kh_counted_d w h)
    (step : GhEchoArrow Z true w y C Y q A N q h) (bz : Rd_entry_d b z h)
    (vw : M.mem v W) (upd : Senv_update_d J z i v z') (yes : Ssat_d J W Sx P F m j z') :
    GhEchoNewMember (M:=M) N h U W v := by
  obtain ⟨wy,_,uy,_,_⟩ := gh_hold_domain Z rival
  obtain ⟨_,_,wt,rw,_⟩ := gh_hold_domain Z top
  have step' := step
  obtain ⟨tn,yn,_,_,_,elem,_,_,fw,_,fix⟩ := step'
  have map : GhHullMap Z w N C Y h := ⟨ty,gh_thin_small Z hw yh,ty C cY,fix,elem⟩
  let φ : Formula 1 2 := .conj ghMoveRud decode
  have cl : φ.FreeClosed := ⟨gh_move_rud_closed,decode_closed⟩
  have sy := (gh_cut_frames Z ty ry hw wy).mpr ⟨α,U,D,rival⟩
  have mY := (gh_move_with_rud Z decode ty).mpr ⟨ry,sy⟩
  obtain ⟨rn,sn⟩ := (gh_move_with_rud Z decode tn).mp (gh_echo_image Z hw _ cl true yh ty cY step mY)
  have fn := (gh_echo_elem_inj Z elem).1
  obtain ⟨β,W',E',dst⟩ := (gh_cut_frames Z tn rn hw (fn.output_mem_of_pairMember fw)).mp sn
  obtain rfl := gh_move_height Z rival dst
  have uW := gh_hold_levels Z hw map ry tn rn base rival dst
  obtain ⟨_,_,wn,rnW,_⟩ := gh_hold_domain Z dst
  have meet (t) : M.mem t W' ↔ M.mem t W ∧ M.mem t N := by
    constructor
    · intro tw
      have tin := tn W' wn t tw
      have tT : M.mem t T := by
        exact inside t (gh_hc_trans N nh t tin)
      exact ⟨gh_rich_rank_up Z tn tt wn wt rnW rw tw tT,tin⟩
    · rintro ⟨tw,tN⟩
      exact gh_rich_rank_up Z tt tn wt wn rw rnW tw tN
  refine ⟨W',uW,meet,?_⟩
  intro t tv
  obtain ⟨a,B,c,S,my,mn,e⟩ := elem
  have tu := (e.member_l J Z hw my mn tv uW).mpr
    ((meet v).mpr ⟨vw,fn.output_mem_of_pairMember tv⟩)
  exact out N h z nh hh step bz v z' upd yes t tu tv


/-- A local formula is allowed any finite tuple from the entire rival image.
Unique definition inside the echo carrier cannot name a successful true
witness; the formula need not be absolute to the outer carrier T. -/
def GhEchoNamed (Y N h v : M.Domain) : Prop :=
  ∃ (p : Nonempty {t // M.mem t Y}) (s : Nonempty {t // M.mem t N})
    (n : Nat) (φ : Formula 1 (n+1)), φ.FreeClosed ∧
    ∃ (η : Env (rt_model_l Y p) n) (ρ : Env (rt_model_l N s) n),
    (∀ i, Rd_entry_d (η.bound i).val (ρ.bound i).val h) ∧
    ∃ vn : M.mem v N, Formula.satisfies (ρ.push ⟨v,vn⟩) φ ∧
      ∀ t : (rt_model_l N s).Domain, Formula.satisfies (ρ.push t) φ → t.val = v

theorem gh_echo_new_member_not_named
    (hw : M.IsOmega w) (map : GhHullMap Z w N C Y h)
    (fresh : GhEchoNewMember (M:=M) N h U W v) :
    ¬ GhEchoNamed (M:=M) Y N h v := by
  rintro ⟨p,s,n,φ,cl,η,ρ,args,vn,yes,unique⟩
  obtain ⟨_,_,_,missing⟩ := fresh
  have law := gh_hull_agree Z hw map p s (.existsE φ) cl η ρ args
  rw [Formula.satisfies_exists_iff, Formula.satisfies_exists_iff] at law
  obtain ⟨t,hit⟩ := law.mpr ⟨⟨v,vn⟩,yes⟩
  obtain ⟨a,an,ta⟩ := (gh_echo_elem_inj Z map.2.2.2.2).1.2.2 t.val t.property
  let u : (rt_model_l N s).Domain := ⟨a,an⟩
  have full := gh_hull_agree Z hw map p s φ cl (η.push t) (ρ.push u) (Fin.cases ta args)
  obtain rfl : a = v := unique u (full.mp hit)
  exact missing t.val ta


/-- A named row and a named input suffice for a single-valued lookup;
no uniform naming of a whole carrier, or elementarity into T, is needed. -/
theorem gh_echo_named_lookup {p p' G G' : M.Domain}
    (tn : M.TransitiveSet N) (elem : GhEchoElem Z w Y N h)
    (pp : Rd_entry_d p p' h) (gg : Rd_entry_d G G' h) (vn : M.mem v N)
    (read : Rd_entry_d p' v G')
    (one : ∀ t, M.mem t N → Rd_entry_d p' t G' → t = v) : GhEchoNamed (M:=M) Y N h v := by
  have fn := (gh_echo_elem_inj Z elem).1
  have py := fn.input_mem_of_pairMember pp
  have pn := fn.output_mem_of_pairMember pp
  have gy := fn.input_mem_of_pairMember gg
  have gn := fn.output_mem_of_pairMember gg
  let a : Nonempty {t // M.mem t Y} := ⟨⟨p,py⟩⟩
  let b : Nonempty {t // M.mem t N} := ⟨⟨v,vn⟩⟩
  let η : Env (rt_model_l Y a) 2 := (ja_env_l (M:=rt_model_l Y a) ⟨G,gy⟩).push ⟨p,py⟩
  let ρ : Env (rt_model_l N b) 2 := (ja_env_l (M:=rt_model_l N b) ⟨G',gn⟩).push ⟨p',pn⟩
  let φ : Formula 1 3 := rd_entry0_m (.bound 1) .newest (.bound 2)
  have ck (t : (rt_model_l N b).Domain) :
      Formula.satisfies (ρ.push t) φ ↔ Rd_entry_d p' t.val G' :=
    (rd_entry0_sat_l (rt_model_ext_l Z.1 tn b) (ρ.push t) (.bound 1) .newest (.bound 2)).trans
      (rt_entry_l tn b Z.1 ⟨p',pn⟩ t ⟨G',gn⟩)
  exact ⟨a,b,2,φ,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,η,ρ,
    Fin.cases pp (Fin.cases gg (fun k => k.elim0)),vn,(ck ⟨v,vn⟩).mpr read,
    fun t test => one t.val t.property ((ck t).mp test)⟩

def GhHoldRivalNewNames (w C Y q y U W P Sx m F b i j A : M.Domain) : Prop :=
  ∀ N h z, Kh_counted_d w N → Kh_counted_d w h → GhEchoArrow Z true w y C Y q A N q h →
    Rd_entry_d b z h → ∀ v z', M.mem v W → Senv_update_d J z i v z' → Ssat_d J W Sx P F m j z' →
      GhEchoNewMember (M:=M) N h U W v ∧ ¬ GhEchoNamed (M:=M) Y N h v

variable {R θ I f g₀ L H Sy r : M.Domain} (φ : Formula 1 2) (cl : φ.FreeClosed)
variable (gap : GhIndexedGap Z w R θ I x f g₀) (wide : GhThinWide Z w R x)

include gap wide cl in
set_option maxHeartbeats 6000000 in
theorem gh_hold_rival_new_names_competition
    (oq : M.IsOrdinal q) (qh : Kh_counted_d w q) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (ch : Kh_counted_d w C) (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (base : GhCutFrame Z C w q x α V E) (small : M.CardinalLessOrEqual J L w) :
    ∃ H y Y U D W P m F k g cy Sy Hy cx Sx Hx r b d i j A,
      (∀ a, M.mem a H ↔ Kh_counted_d w a) ∧ M.mem y R ∧ ¬M.mem y L ∧ ¬Od_d y ∧
      Kh_counted_d w Y ∧ M.TransitiveSet Y ∧ Rd_closed_d Y ∧ M.mem C Y ∧
      GhCutFrame Z Y w q y α U D ∧ GhMovePoint (M:=M) φ Y q y ∧
      GhCutFrame Z T w q x α W P ∧ GhExitTape Z w q x α V m F k g ∧
      GhHoldTable Z Y w U D m F cy Sy Hy ∧ GhHoldTable Z T w W P m F cx Sx Hx ∧
      M.mem r m ∧ M.mem b D ∧ Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧
      M.mem i w ∧ M.mem j r ∧ ¬Ssat_d J U Sy D F m r b ∧ M.mem A H ∧
      GhHoldRivalUniform Z H w C Y q y U D Sy W P Sx m F r A ∧
      GhHoldRivalEscapes Z H w C Y q y W P Sx m F r b i j A ∧
      GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A := by
  obtain ⟨H,y,Y,U,D,W,P,m,F,k,g,cy,Sy,Hy,cx,Sx,Hx,r,b,d,i,j,A,hc,yr,out,non,yh,ty,ry,cY,
    rival,pass,top,tape,tab,table,rm,bd,rd,op,iw,jr,neg,ah,cut,escape,miss⟩ :=
    gh_hold_rival_uniform_competition Z φ cl gap wide oq qh tt rt inside root test ch tc rc base small
  refine ⟨H,y,Y,U,D,W,P,m,F,k,g,cy,Sy,Hy,cx,Sx,Hx,r,b,d,i,j,A,hc,yr,out,non,yh,ty,ry,cY,
    rival,pass,top,tape,tab,table,rm,bd,rd,op,iw,jr,neg,ah,cut,escape,?_⟩
  intro N h z nh hh step bz v z' vw upd yes
  have ex := gh_hold_rival_new_member Z gap.real.1 tt inside yh ty ry cY base rival top miss nh hh step bz vw upd yes
  have map : GhHullMap Z w N C Y h :=
    ⟨ty,gh_thin_small Z gap.real.1 yh,ty C cY,step.2.2.2.2.2.2.2.2.2.2,step.2.2.2.2.2.1⟩
  exact ⟨ex,gh_echo_new_member_not_named Z gap.real.1 map ex⟩

#print axioms gh_hold_rival_new_member
#print axioms gh_echo_new_member_not_named
#print axioms gh_echo_named_lookup
#print axioms gh_hold_rival_new_names_competition
end UltimateL.Intro.RankMarker

