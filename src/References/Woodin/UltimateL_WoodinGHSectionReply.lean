import UltimateL_WoodinGHSectionColumn

/-! A real name for the top child row can be included in every
requested HC challenge. Being in the reply does not put the decoded
row in the range of the elementary arrow. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable {N W' Sx Sy Hy Hx θ I cy cx : M.Domain}

variable {G₀ Q₀ B₀ : M.Domain}

def GhSectionReply (w R f g E G₀ C Y q y A b W P Sx m F r i j c a : M.Domain) : Prop :=
  ∃ N h z v z' p l, Kh_counted_d w N ∧ Kh_counted_d w h ∧ M.mem a N ∧ M.mem c N ∧
    GhEchoArrow Z true w y C Y q A N q h ∧ Rd_entry_d b z h ∧ M.mem z P ∧
    Ssat_d J W Sx P F m r z ∧ M.mem v W ∧ Senv_update_d J z i v z' ∧
    Ssat_d J W Sx P F m j z' ∧ M.mem p R ∧ Rd_entry_d p z' G₀ ∧
    GhSectionBit (M:=M) w f g E p c ∧ GhSectionColumn Z w R f g E G₀ W P Sx m F z i j l ∧
    ∀ probes : List (M.Domain × M.Domain), (∀ d ∈ probes, Rd_entry_d d.1 d.2 h) →
      ∃ Q₀ Q B₀ B, Rd_entry_d Q₀ Q h ∧ Rd_entry_d B₀ B h ∧
        (∀ t, M.mem t Q ↔ t ∈ probes.map Prod.snd) ∧
        GhFiniteProbeCell (M:=M) W Q B v ∧ GhFiniteProbeCell (M:=M) W Q B B ∧
        ∃ d p', M.mem d P ∧ Senv_update_d J z i B d ∧ ¬ Ssat_d J W Sx P F m j d ∧
          M.mem p' R ∧ Rd_entry_d p' d G₀ ∧ ¬ GhSectionBit (M:=M) w f g E p' c

variable (φ : Formula 1 2) (cl : φ.FreeClosed)
variable (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)

include gap wide cl in
set_option maxHeartbeats 6500000 in
theorem gh_section_competition
    (graph : GhSectionGraph Z w R f g E T G₀)
    (oq : M.IsOrdinal q) (qh : Kh_counted_d w q)
    (inside : ∀ a, Kh_counted_d w a → M.mem a T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (ch : Kh_counted_d w C) (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (base : GhCutFrame Z C w q x α V E') (small : M.CardinalLessOrEqual J L w) :
    ∃ y Y U D W P m F k g' r b d i j A Sx Sy c,
      M.mem y R ∧ ¬ M.mem y L ∧ ¬ Od_d y ∧
      GhCutFrame Z Y w q y α U D ∧ GhCutFrame Z T w q x α W P ∧
      GhExitTape Z w q x α V m F k g' ∧ M.mem r m ∧ M.mem b D ∧
      Rd_entry_d r d F ∧ Sop_d J 3 d i j ∧ M.mem i w ∧ M.mem j r ∧
      ¬ Ssat_d J U Sy D F m r b ∧ M.mem c R ∧
      (∀ p a, Rd_entry_d p a G₀ →
        (GhSectionBit (M:=M) w f g E p c ↔ Ssat_d J W Sx P F m j a)) ∧
      GhHoldRivalNewNames Z w C Y q y U W P Sx m F b i j A ∧
      ∀ a, Kh_counted_d w a → GhSectionReply Z w R f g E G₀ C Y q y A b W P Sx m F r i j c a := by
  have tt := graph.transitive
  obtain ⟨_,_,_,lim,lev⟩ := graph.level
  have rt := plain_jensen_limit_rud Z lim lev
  obtain ⟨H,y,Y,U,D,W,P,m,F,k,g',cy,Sy,Hy,cx,Sx,Hx,r,b,d,i,j,A,hc,yr,out,non,yh,ty,ry,cY,
    rival,_,frame,tape,_,top,rm,bd,rd,op,iw,jr,neg,_,_,escape,names⟩ :=
    gh_hold_rival_new_names_competition Z φ cl gap wide oq qh tt rt inside root test ch tc rc base small
  obtain ⟨_,_,sp,pr,_,ev⟩ := gh_hold_contents Z top
  have jm := pr.2.1.1.transitive r rm j jr
  obtain ⟨c,cr,row⟩ := gh_section_row Z graph top jm
  refine ⟨y,Y,U,D,W,P,m,F,k,g',r,b,d,i,j,A,Sx,Sy,c,yr,out,non,rival,frame,tape,rm,bd,rd,op,
    iw,jr,neg,cr,row,names,?_⟩
  intro a ah
  have hw := gap.real.1
  have smallc := (gh_counted_omega_reals Z hw).2 c (fn0_of_function_l K ((gap.real.2 c).mp cr))
  obtain ⟨B,tB,sB,cB,aB⟩ := gh_hull_support Z hw smallc ah
  obtain ⟨N,h,z,nh,hh,bn,step,bz,zp,pos,v,z',vw,up,yes⟩ :=
    escape B ((hc B).mpr (gh_counted_subset Z hw tB sB fun _ => id))
  obtain ⟨l,column⟩ := gh_section_column Z graph top zp iw jm
  obtain ⟨p,pp,pz⟩ := graph.onto z' (tt P sp.1 z' (gh_hold_sat_mem Z pr ev jm yes))
  refine ⟨N,h,z,v,z',p,l,nh,hh,step.1 B bn a aB,step.1 B bn c cB,step,bz,zp,pos,vw,up,yes,
    pp,pz,(row p z' pz).mpr yes,column,?_⟩
  intro probes named
  obtain ⟨_,Q₀,Q,B₀,s,_,qq,bb,key,_,_,_,cell,_⟩ :=
    gh_hold_rival_nonempty_probe_cell Z hw tt inside tc yh ty ry cY base frame names
      nh hh step bz vw up yes probes named
  obtain ⟨_,other,d',dp,write,no,_⟩ := gh_section_canonical_failure Z tt rt inside frame top names
    nh hh step bz zp iw bb cell ⟨vw,z',up,yes⟩
  obtain ⟨p',pr',pd⟩ := graph.onto d' (tt P sp.1 d' dp)
  exact ⟨Q₀,Q,B₀,s,qq,bb,key,cell,other,d',p',dp,write,no,pr',pd,fun h' => no ((row p' d' pd).mp h')⟩

#print axioms gh_section_competition
end UltimateL.Intro.RankMarker
