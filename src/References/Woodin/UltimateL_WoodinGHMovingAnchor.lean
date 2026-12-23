import UltimateL_WoodinGHMovingReply

/-! The moving branch from the original hypotheses. The initial split
is chosen before any later challenges. On the x-side its initialization
also maps back to the actual computation at the original ordinal q. -/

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
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}

variable {I θ : M.Domain} (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)

def GhMovingOrigin (w q x T j U D m F k g R : M.Domain) : Prop :=
  ∃ α V E h S, GhCutFrame Z T w q x α V E ∧ Rd_entry_d U V j ∧ Rd_entry_d g h j ∧
    GhMovingInput Z T w q x α V E m F k h S ∧ Ssat_d J V S E F m k h ∧
    GhMovingTransport Z w j m F U R D V S E

include gap wide cl in
set_option maxHeartbeats 5400000 in
theorem gh_moving_anchor (big : ¬ Kh_counted_d w q)
    (tt : M.TransitiveSet T) (rd : Rd_closed_d T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x) :
    ∃ a B j r, GhHullMap Z w T a B j ∧ Rd_entry_d r q j ∧ Rd_entry_d x x j ∧
      M.IsOrdinal r ∧ Kh_counted_d w r ∧ M.mem r q ∧
      GhMovingAt Z (ghRichOriginal φ) w x r a B ∧ GhEchoAnswers Z φ false w q x ∧
      ∀ L, M.CardinalLessOrEqual J L w →
        ∃ y b A, M.mem y R ∧ ¬ M.mem y L ∧ ¬ Od_d y ∧ y ≠ x ∧
          GhMovingAt Z (ghRichOriginal φ) w y r b A ∧ GhEchoAnswers Z φ false w q y ∧
          ∃ C s α β U D W P m F k u v X Y,
            GhMovingPair Z φ w x y r a B C s α β U D W P m F k u v X Y ∧
            GhMovingOrigin Z w q x T j U D m F k u X := by
  have hw := gap.real.1
  have wh := (gh_counted_omega_reals Z hw).1
  obtain ⟨a,B,j,r,_,map,rq,xx,ord,rh,lt,start,ans,rivals⟩ :=
    gh_moving_competition Z φ cl gap wide big tt rd inside root test wh
  obtain ⟨ta,ra,wa,_,rb,_⟩ := gh_moving_frame Z hw φ start
  obtain ⟨δ,V,E,original⟩ := (gh_cut_frames Z tt rd hw (inside w wh)).mp root
  refine ⟨a,B,j,r,map,rq,xx,ord,rh,lt,start,ans,?_⟩
  intro L small
  obtain ⟨y,b,A,yr,out,non,ne,other,answers⟩ := rivals L small
  obtain ⟨C,s,α,β,U,D,W,P,m,F,k,u,v,X,Y,pair⟩ := gh_moving_pair Z hw φ cl start other ne
  refine ⟨y,b,A,yr,out,non,ne,other,answers,C,s,α,β,U,D,W,P,m,F,k,u,v,X,Y,pair,?_⟩
  obtain ⟨_,_,_,first,_,left,_,path,_⟩ := pair
  obtain ⟨h,S,_,uv,uh,actual,move⟩ :=
    gh_moving_image Z hw map rb tt rd ta ra wa rq xx first original left
  have yes := (move.rows k left.2.1 u left.2.2.1 h uh).2.mp path.2.2.2.1.1
  exact ⟨δ,V,E,h,S,original,uv,uh,actual,yes,move⟩

variable {α' β' W' P' Y' X' h' l' o' : M.Domain}

set_option maxHeartbeats 5800000 in
/-- Both challenges may be issued after the path and its particular
strict child have been selected. The output includes the images of both
endpoints, with the same child, the same sign and the same root program. -/
theorem gh_moving_descend
    (pair : GhMovingPair Z φ w x y r a B C s α β U D W P m F k g h R S)
    (path : GhMovingPath Z w U R D W S P F m k g h i u v)
    (edge : GhMovingEdge Z w U R D W S P F m i u v l b c)
    (dh : Kh_counted_d w d) (eh : Kh_counted_d w e) :
    ∃ B' r' f α' X D' g' R' C' s' t β' Y P' h' S' u' v' b' c',
      GhMovingResult Z φ w a B r x x α U D m F k g R d B' r' f α' X D' g' R' ∧
      GhMovingResult Z φ w B C s y x β W P m F k h S e C' s' t β' Y P' h' S' ∧
      Rd_entry_d u u' f ∧ Rd_entry_d v v' t ∧ Rd_entry_d b b' f ∧ Rd_entry_d c c' t ∧
      GhMovingPath Z w X R' D' Y S' P' F m k g' h' i u' v' ∧
      GhMovingEdge Z w X R' D' Y S' P' F m i u' v' l b' c' ∧ M.mem l i ∧
      GhMovingPath Z w X R' D' Y S' P' F m k g' h' l b' c' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,one,two⟩ := pair
  obtain ⟨B',r',f,α',X,D',g',R',first⟩ := one d dh
  obtain ⟨C',s',t,β',Y,P',h',S',second⟩ := two e eh
  have left := first.2.2.2.2.2.2.2.2.2.2.2
  have right := second.2.2.2.2.2.2.2.2.2.2.2
  have gg := first.2.2.2.2.2.2.2.2.2.1
  have hh := second.2.2.2.2.2.2.2.2.2.1
  obtain ⟨u',uu⟩ := left.total u edge.2.1
  obtain ⟨v',vv⟩ := right.total v edge.2.2.1
  obtain ⟨b',bb⟩ := left.total b edge.2.2.2.2.2.1
  obtain ⟨c',cc⟩ := right.total c edge.2.2.2.2.2.2.1
  have reach := gh_moving_path_image Z left right path gg hh uu vv
  have step := gh_moving_edge_image Z left right edge uu vv bb cc
  exact ⟨B',r',f,α',X,D',g',R',C',s',t,β',Y,P',h',S',u',v',b',c',
    first,second,uu,vv,bb,cc,reach,step,gh_moving_follow Z reach step⟩

#print axioms gh_moving_anchor
#print axioms gh_moving_descend
end UltimateL.Intro.RankMarker
