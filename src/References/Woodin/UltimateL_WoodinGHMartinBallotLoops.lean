import UltimateL_WoodinGHMartinWeave

/-! Solve two finite systems of response equations in the ambient
model. These are the counterplays for decision and binary meet.
All strategies and all plays live in that same model. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e B δ Q H T G P Y σ E O N L U X V W A D F n m a b c s t u v x y z f g h r k i j : M.Domain}

set_predicate GhMSReplyWeave / ghMSReplyWeave_m (w R L D f g t y) in M :=
  ⟪∃ x ∈ R, ∃ v ∈ R, rd_entry0_sat_l(t,x,f) ∧ rd_entry0_sat_l(t,v,g) ∧ GhMSWeave(w,L,D,x,v,y)⟫

theorem gh_martin_weave_delay (real : Baire_d J w R) (lanes : GhMSLanes Z w L D)
    (slow : GhOneDelay Z w R f) (reply : GhMSReplyMap (M:=M) w R g) :
    ∃ h, GhOneDelay Z w R h ∧ ∀ t y, Rd_entry_d t y h → GhMSReplyWeave (M:=M) w R L D f g t y := by
  obtainₛ (point) h,hf,hr := ⟪t ∈ R ↦ y ∈ R | y ∈ R ∧ GhMSReplyWeave(w,R,L,D,f,g,t,y)⟫ using J
  case total =>
    intro t tr
    obtain ⟨x,xr,tx⟩ := slow.1.2.2 t tr
    obtain ⟨v,vr,tv⟩ := reply.1.2.1 t tr
    obtain ⟨y,yr,h⟩ := gh_martin_weave Z real lanes xr vr
    exact ⟨y,yr,x,xr,v,vr,tx,tv,h⟩
  case unique =>
    rintro t _ y z ⟨yr,x,xr,v,vr,tx,tv,a⟩ ⟨zr,x',_,v',_,tx',tv',b⟩
    obtain rfl := slow.1.1.2 _ _ _ tx tx'
    obtain rfl := (fn0_function_l K reply.1).1.2 _ _ _ tv tv'
    exact gh_martin_weave_unique Z real yr zr a b
  have read t y (ty : Rd_entry_d t y h) := ((hr t y).mp ty).2.2
  refine ⟨h,⟨hf,?_⟩,read⟩
  intro p pw q qw qp t tr t' tr' y _ y' _ ty ty' init
  obtain ⟨x,xr,v,_,tx,tv,a⟩ := read _ _ ty
  obtain ⟨x',xr',v',_,tx',tv',b⟩ := read _ _ ty'
  exact gh_martin_weave_step Z real.1 lanes pw qw qp a b
    (slow.2 p pw q qw qp t tr t' tr' x xr x' xr' tx tx' init)
    (reply.2 p t t' v v' pw tv tv' init)

theorem gh_martin_delay_reply (hw : M.IsOmega w) (slow : GhOneDelay Z w R f) :
    GhMSReplyMap (M:=M) w R f := by
  refine ⟨fn0_of_function_l K slow.1,?_⟩
  intro p x x' y y' pw xy xy' near
  obtain ⟨q,qp,qw⟩ := hw.1.2 p pw
  have agree := slow.2 p pw q qw qp x (slow.1.input_mem_of_pairMember xy)
    x' (slow.1.input_mem_of_pairMember xy') y (slow.1.output_mem_of_pairMember xy)
    y' (slow.1.output_mem_of_pairMember xy') xy xy' near
  exact fun i ip => agree i ((qp i).mpr (.inl ip))

theorem gh_martin_decision_loop (real : Baire_d J w R) (lanes : GhMSLanes Z w L D)
    (one : GhOneDelay Z w R f) (two : GhOneDelay Z w R g) :
    ∃ y x v, M.mem y R ∧ Rd_entry_d y x f ∧ Rd_entry_d y v g ∧ GhMSWeave (M:=M) w L D x v y := by
  obtain ⟨h,slow,read⟩ := gh_martin_weave_delay Z real lanes one (gh_martin_delay_reply Z real.1 two)
  obtain ⟨y,yr,yy⟩ := gh_martin_delayed_fixed Z real slow
  obtain ⟨x,_,v,_,yx,yv,mix⟩ := read y y yy
  exact ⟨y,x,v,yr,yx,yv,mix⟩

set_option maxHeartbeats 1800000 in
theorem gh_martin_meet_loop (real : Baire_d J w R) (lanes : GhMSLanes Z w L D)
    (one : GhOneDelay Z w R f) (left : GhMSReplyMap (M:=M) w R g)
    (right : GhMSReplyMap (M:=M) w R h) :
    ∃ y x z a b, M.mem y R ∧ M.mem z R ∧ Rd_entry_d y x f ∧ GhMSWeave (M:=M) w L D x y z ∧
      Rd_entry_d z a g ∧ Rd_entry_d z b h ∧ GhMSWeave (M:=M) w L D a b y := by
  obtainₛ (point) idw,idf,idr := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ x = y⟫ using J
  have self : GhMSReplyMap (M:=M) w R idw := by
    refine ⟨fn0_of_function_l K idf,?_⟩
    intro p x x' y y' _ xy xy' near
    obtain rfl := ((idr x y).mp xy).2.2
    obtain rfl := ((idr x' y').mp xy').2.2
    exact near
  obtain ⟨u,slow,read⟩ := gh_martin_weave_delay Z real lanes one self
  obtainₛ (point) v,vf,vr := ⟪z ∈ R ↦ y ∈ R | y ∈ R ∧ GhMSReplyWeave(w,R,L,D,g,h,z,y)⟫ using J
  case total =>
    intro z zr
    obtain ⟨a,ar,za⟩ := left.1.2.1 z zr
    obtain ⟨b,br,zb⟩ := right.1.2.1 z zr
    obtain ⟨y,yr,mix⟩ := gh_martin_weave Z real lanes ar br
    exact ⟨y,yr,a,ar,b,br,za,zb,mix⟩
  case unique =>
    rintro z _ y y' ⟨yr,a,_,b,_,za,zb,l⟩ ⟨yr',a',_,b',_,za',zb',r⟩
    obtain rfl := (fn0_function_l K left.1).1.2 _ _ _ za za'
    obtain rfl := (fn0_function_l K right.1).1.2 _ _ _ zb zb'
    exact gh_martin_weave_unique Z real yr yr' l r
  obtain ⟨F,ff,law⟩ := ZF.exists_compositionFunction Z J slow.1 vf
  have delay : GhOneDelay Z w R F := by
    refine ⟨ff,?_⟩
    intro p pw q qw qp y yr y' yr' r _ r' _ yr₀ yr₁ near
    obtain ⟨_,z,yz,zr⟩ := (law y r).mp yr₀
    obtain ⟨_,z',yz',zr'⟩ := (law y' r').mp yr₁
    have same := slow.2 p pw q qw qp y yr y' yr' z (slow.1.output_mem_of_pairMember yz)
      z' (slow.1.output_mem_of_pairMember yz') yz yz' near
    obtain ⟨a,_,b,_,za,zb,l⟩ := ((vr _ _).mp zr).2.2
    obtain ⟨a',_,b',_,za',zb',r₀⟩ := ((vr _ _).mp zr').2.2
    exact gh_martin_weave_step Z real.1 lanes pw qw qp l r₀ (left.2 _ _ _ _ _ qw za za' same)
      (right.2 _ _ _ _ _ pw zb zb' (fun i ip => same i ((qp i).mpr (.inl ip))))
  obtain ⟨y,yr,yy⟩ := gh_martin_delayed_fixed Z real delay
  obtain ⟨_,z,yz,zy⟩ := (law y y).mp yy
  obtain ⟨x,_,t,_,yx,yt,l⟩ := read y z yz
  have eq : t = y := ((idr _ _).mp yt).2.2.symm
  subst t
  obtain ⟨a,_,b,_,za,zb,r⟩ := ((vr _ _).mp zy).2.2
  exact ⟨y,x,z,a,b,yr,slow.1.output_mem_of_pairMember yz,yx,l,za,zb,r⟩

#print axioms gh_martin_weave_delay
#print axioms gh_martin_delay_reply
#print axioms gh_martin_decision_loop
#print axioms gh_martin_meet_loop
end UltimateL.Intro.RankMarker
