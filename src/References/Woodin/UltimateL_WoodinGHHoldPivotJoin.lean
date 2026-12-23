import UltimateL_WoodinGHHoldPivotCopies

/-! Two already chosen pivot copies need not contain one another's image.  Merge
the two actual elementary ranges in the original carrier before collapsing.
Both transition maps fix every member of the specified rival carrier, not
merely the orbits of its witnesses.  No transitivity or hereditary countability
of the uncollapsed ranges is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w A B C N T Y e h k : M.Domain}

private theorem gh_echo_factor_of_cover (old : GhEchoElem Z w B T e)
    (fresh : GhEchoElem Z w N T h)
    (cover : ∀ x z, Rd_entry_d x z e → ∃ y, M.mem y N ∧ Rd_entry_d y z h) :
    ∃ f, GhEchoElem Z w B N f ∧
      ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z h → Rd_entry_d x z e := by
  have ie := gh_echo_elem_inj Z old
  have ih := gh_echo_elem_inj Z fresh
  obtainₛ (point) f,fn,law := ⟪x ∈ B ↦ y ∈ N |
    ∃ z, rd_entry0_sat_l(x,z,e) ∧ rd_entry0_sat_l(y,z,h)⟫ using J
  case value =>
    intro x xb
    obtain ⟨z,_,xz⟩ := ie.1.2.2 x xb
    obtain ⟨y,yn,yz⟩ := cover x z xz
    refine ⟨y,yn,⟨z,xz,yz⟩,?_⟩
    rintro y' ⟨z',xz',yz'⟩
    obtain rfl := ie.1.1.2 x z z' xz xz'
    exact ih.2 y y' z yz yz'
  have comm x y z (xy : Rd_entry_d x y f) (yz : Rd_entry_d y z h) : Rd_entry_d x z e := by
    obtain ⟨t,xt,yt⟩ := ((law x y).mp xy).2
    exact ih.1.1.2 y t z yt yz ▸ xt
  exact ⟨f,gh_echo_factor Z old fresh fn comm,comm⟩

set_option maxHeartbeats 3200000 in
theorem gh_echo_pair_hull (hw : M.IsOmega w) (dc : Dc_d J w) (tt : M.TransitiveSet T)
    (ta : M.TransitiveSet A) (ne : ∃ z, M.mem z A) (at' : M.MemberSubset A T)
    (sa : M.CardinalLessOrEqual J A w) (ya : M.MemberSubset Y A)
    (left : GhHullMap Z w T Y B e) (right : GhHullMap Z w T Y C k) :
    ∃ N h f g, GhHullMap Z w T A N h ∧ GhHullMap Z w N Y B f ∧ GhHullMap Z w N Y C g ∧
      (∀ x y z, Rd_entry_d x y f → Rd_entry_d y z h → Rd_entry_d x z e) ∧
      (∀ x y z, Rd_entry_d x y g → Rd_entry_d y z h → Rd_entry_d x z k) := by
  have l : GhEchoElem Z w B T e := left.2.2.2.2
  have r : GhEchoElem Z w C T k := right.2.2.2.2
  obtain ⟨P,pt,sp,rp⟩ := gh_echo_range Z (gh_echo_elem_inj Z l) left.2.1
  obtain ⟨Q,qt,sq,rq⟩ := gh_echo_range Z (gh_echo_elem_inj Z r) right.2.1
  obtainₛ U,pu := ⟪P ∪ Q⟫
  obtainₛ V,av := ⟪A ∪ U⟫
  have ut : M.MemberSubset U T := fun z zu => ((pu z).mp zu).elim (pt z) (qt z)
  have vt : M.MemberSubset V T := fun z zv => ((av z).mp zv).elim (at' z) (ut z)
  have vs := ZF.countable_union_two_l J Z hw sa (ZF.countable_union_two_l J Z hw sp sq pu) av
  obtain ⟨u,ua⟩ := ne
  obtain ⟨c,R,mt,read⟩ := smdl_membership_l J Z ⟨u,at' u ua⟩
  obtain ⟨D,d,S,sub,vd,⟨p,pinj⟩,el⟩ := gh_countable_elementary Z hw dc mt
    ⟨u,(av u).mpr (.inl ua)⟩ vt vs
  obtain ⟨N,F,h,m,H,tn,iso,bij,inv,mc,emb⟩ :=
    selem_collapse_l Z hw tt ⟨mt,read⟩ sub el
  have ad : M.MemberSubset A D := fun z za => vd _ ((av z).mpr (.inl za))
  have fixes (z) (za : M.mem z A) : M.mem z N ∧ Rd_entry_d z z h := by
    obtain ⟨y,yn,zy⟩ := iso.function.2.1 z (ad z za)
    obtain rfl := mc_fixed_transitive_l (ZF.models_kpi_l Z) ta ad za
      (iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) tn zy)
    exact ⟨yn,(inv z z).mpr zy⟩
  have he : GhEchoElem Z w N T h := ⟨m,H,c,R,mc,⟨mt,read⟩,emb⟩
  have fresh : GhHullMap Z w T A N h :=
    ⟨tn,ZF.exists_compositionInjection Z J bij.1 pinj,fun z za => (fixes z za).1,
      fun z za => (fixes z za).2,he⟩
  obtain ⟨f,ef,cf⟩ := gh_echo_factor_of_cover Z l he (fun x z xz =>
    bij.2 z (vd z ((av z).mpr (.inr ((pu z).mpr (.inl (rp x z xz)))))))
  obtain ⟨g,eg,cg⟩ := gh_echo_factor_of_cover Z r he (fun x z xz =>
    bij.2 z (vd z ((av z).mpr (.inr ((pu z).mpr (.inr (rq x z xz)))))))
  exact ⟨N,h,f,g,fresh,
    ⟨left.1,left.2.1,left.2.2.1,fun z zy => gh_echo_fix Z left fresh ef cf zy (ya z zy),ef⟩,
    ⟨right.1,right.2.1,right.2.2.1,fun z zy => gh_echo_fix Z right fresh eg cg zy (ya z zy),eg⟩,
    cf,cg⟩

/- A fresh HC challenge may be received after *both* copies are chosen.
The upper and both transition arrows fix the literal witnesses in Y. -/
set_option maxHeartbeats 1800000 in
theorem gh_hold_pivot_join {a v b : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
    (tt : M.TransitiveSet T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (yh : Kh_counted_d w Y) (ah : Kh_counted_d w a) (vy : M.mem v Y) (by' : M.mem b Y)
    (left : GhHullMap Z w T Y B e) (right : GhHullMap Z w T Y C k) :
    ∃ N h f g, Kh_counted_d w N ∧ M.mem a N ∧ M.mem Y N ∧
      GhHullMap Z w T Y N h ∧ GhHullMap Z w N Y B f ∧ GhHullMap Z w N Y C g ∧
      (∀ x y z, Rd_entry_d x y f → Rd_entry_d y z h → Rd_entry_d x z e) ∧
      (∀ x y z, Rd_entry_d x y g → Rd_entry_d y z h → Rd_entry_d x z k) ∧
      Rd_entry_d v v h ∧ Rd_entry_d b b h ∧ Rd_entry_d v v f ∧ Rd_entry_d b b f ∧
        Rd_entry_d v v g ∧ Rd_entry_d b b g := by
  obtain ⟨A,ta,sa,ya,aa⟩ := gh_hull_support Z hw yh ah
  have at' := tt A (inside A (gh_counted_subset Z hw ta sa (fun _ => id)))
  have sub := ta Y ya
  obtain ⟨N,h,f,g,fresh,le,ri,lc,rc⟩ := gh_echo_pair_hull Z hw dc tt ta ⟨Y,ya⟩ at' sa sub left right
  have back : GhHullMap Z w T Y N h :=
    ⟨fresh.1,fresh.2.1,fun z zy => fresh.2.2.1 z (sub z zy),
      fun z zy => fresh.2.2.2.1 z (sub z zy),fresh.2.2.2.2⟩
  exact ⟨N,h,f,g,gh_counted_subset Z hw fresh.1 fresh.2.1 (fun _ => id),
    fresh.2.2.1 a aa,fresh.2.2.1 Y ya,back,le,ri,lc,rc,back.2.2.2.1 v vy,
    back.2.2.2.1 b by',le.2.2.2.1 v vy,le.2.2.2.1 b by',ri.2.2.2.1 v vy,ri.2.2.2.1 b by'⟩

/- If the first old copy already factors the original source, the original
map also factors through the *new* common hull.  Unlike an equality imposed
on an externally chosen map, the resulting factor is a set in the model. -/
private theorem gh_echo_lift_cone {S L : M.Domain} {p i t f : M.Domain}
    (src : GhEchoElem Z w S T p) (one : GhEchoElem Z w S L i)
    (two : GhEchoElem Z w L N f) (back : GhEchoElem Z w N T h)
    (first : ∀ x y z, Rd_entry_d x y i → Rd_entry_d y z t → Rd_entry_d x z p)
    (next : ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z h → Rd_entry_d x z t) :
    ∃ k, GhEchoElem Z w S N k ∧
      ∀ x y z, Rd_entry_d x y k → Rd_entry_d y z h → Rd_entry_d x z p := by
  have ip := gh_echo_elem_inj Z src
  have ii := gh_echo_elem_inj Z one
  have it := gh_echo_elem_inj Z two
  have ih := gh_echo_elem_inj Z back
  apply gh_echo_factor_of_cover Z src back
  intro x z xz
  obtain ⟨y,yl,xy⟩ := ii.1.2.2 x (ip.1.input_mem_of_pairMember xz)
  obtain ⟨n,nn,yn⟩ := it.1.2.2 y yl
  obtain ⟨z',_,nz'⟩ := ih.1.2.2 n nn
  obtain rfl := ip.1.1.2 x z z' xz (first x y z' xy (next y n z' yn nz'))
  exact ⟨n,nn,nz'⟩

/- Equality here is equality of literal graph entries in the chosen upper
hull.  Commutation only after applying the ambient map is not the conclusion. -/
private theorem gh_echo_cone_triangle {S L : M.Domain} {p i t f : M.Domain}
    (src : GhEchoElem Z w S T p) (one : GhEchoElem Z w S L i)
    (two : GhEchoElem Z w L N f) (back : GhEchoElem Z w N T h)
    (lift : GhEchoElem Z w S N k)
    (first : ∀ x y z, Rd_entry_d x y i → Rd_entry_d y z t → Rd_entry_d x z p)
    (next : ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z h → Rd_entry_d x z t)
    (endMap : ∀ x y z, Rd_entry_d x y k → Rd_entry_d y z h → Rd_entry_d x z p)
    (x y n : M.Domain) (xy : Rd_entry_d x y i) (yn : Rd_entry_d y n f) : Rd_entry_d x n k := by
  have ip := gh_echo_elem_inj Z src
  have ii := gh_echo_elem_inj Z one
  have jf := gh_echo_elem_inj Z two
  have ih := gh_echo_elem_inj Z back
  have ik := gh_echo_elem_inj Z lift
  obtain ⟨u,un,xu⟩ := ik.1.2.2 x (ii.1.input_mem_of_pairMember xy)
  obtain ⟨z,_,nz⟩ := ih.1.2.2 n (jf.1.output_mem_of_pairMember yn)
  obtain ⟨z',_,uz⟩ := ih.1.2.2 u un
  obtain rfl := ip.1.1.2 x z z' (first x y z xy (next y n z yn nz)) (endMap x u z' xu uz)
  obtain rfl := ih.2 n u _ nz uz
  exact xu

/- The directed upper bound is itself a live copy, not just a common
ambient structure.  The two old carriers may have been selected for
entirely different earlier challenges. -/
set_option maxHeartbeats 5200000 in
theorem gh_hold_pivot_join_live {S L q x y α X A₀ V E U D W₀ P₀ r u v b a i h₀ h₁ : M.Domain}
    (φ : Formula 1 2) (hw : M.IsOmega w) (dc : Dc_d J w) (cl : φ.FreeClosed)
    (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (root : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (orig : GhHullMap Z w T B C e) (bc : M.mem B C) (rc : Rd_closed_d C)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (base : GhCutFrame Z B w q x α X A₀) (first : GhCutFrame Z C w q x α V E)
    (globalFrame : GhCutFrame Z T w q x α W₀ P₀)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (cy : M.mem C Y) (second : GhCutFrame Z Y w q y α U D)
    (live : GhHoldLive Z e w q x α V U W₀ E D P₀ r u v b)
    (one : GhHullMap Z w S B C i) (left : GhHullMap Z w T Y S h₀)
    (right : GhHullMap Z w T Y L h₁)
    (early : ∀ x y z, Rd_entry_d x y i → Rd_entry_d y z h₀ → Rd_entry_d x z e)
    (ah : Kh_counted_d w a) :
    ∃ N h f g k W P, Kh_counted_d w N ∧ M.mem a N ∧ M.mem Y N ∧
      GhHullMap Z w T Y N h ∧ GhHullMap Z w N Y S f ∧ GhHullMap Z w N Y L g ∧
      (∀ x y z, Rd_entry_d x y f → Rd_entry_d y z h → Rd_entry_d x z h₀) ∧
      (∀ x y z, Rd_entry_d x y g → Rd_entry_d y z h → Rd_entry_d x z h₁) ∧
      GhHullMap Z w N B C k ∧
      (∀ x y z, Rd_entry_d x y k → Rd_entry_d y z h → Rd_entry_d x z e) ∧
      (∀ x y z, Rd_entry_d x y i → Rd_entry_d y z f → Rd_entry_d x z k) ∧
      (∀ j, GhHullMap Z w L B C j →
        (∀ x y z, Rd_entry_d x y j → Rd_entry_d y z h₁ → Rd_entry_d x z e) →
        ∀ x y z, Rd_entry_d x y j → Rd_entry_d y z g → Rd_entry_d x z k) ∧
      Rd_closed_d N ∧ GhCutFrame Z N w q x α W P ∧ GhMovePoint (M:=M) φ N q x ∧
      GhHoldLive Z k w q x α V U W E D P r u v b := by
  have lv := live
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,vu,_,bd,_⟩ := lv
  obtain ⟨_,_,uy,_,ds⟩ := gh_hold_domain Z second
  have vy := ty U uy v vu
  have by' := ty D ds.1 b bd
  obtain ⟨N,h,f,g,nh,an,yn,back,le,ri,lc,gc,hv,hb,_⟩ :=
    gh_hold_pivot_join Z hw dc tt inside yh ah vy by' left right
  have cs : M.MemberSubset C Y := ty C cy
  have bs : M.MemberSubset B Y := fun z zb => cs z (orig.1 B bc z zb)
  have backB : GhHullMap Z w T B N h :=
    ⟨back.1,back.2.1,fun z zb => back.2.2.1 z (bs z zb),
      fun z zb => back.2.2.2.1 z (bs z zb),back.2.2.2.2⟩
  obtain ⟨k,elem,comm⟩ := gh_echo_lift_cone Z
    (show GhEchoElem Z w C T e from orig.2.2.2.2)
    (show GhEchoElem Z w C S i from one.2.2.2.2)
    (show GhEchoElem Z w S N f from le.2.2.2.2)
    (show GhEchoElem Z w N T h from back.2.2.2.2) early lc
  have src : GhHullMap Z w N B C k :=
    ⟨orig.1,orig.2.1,orig.2.2.1,fun z zb => gh_echo_fix Z orig back elem comm zb (bs z zb),elem⟩
  have wc := (gh_hold_domain Z first).1
  have oldRoot := (gh_cut_frames Z orig.1 rc hw wc).mpr ⟨α,V,E,first⟩
  have qy := cs q oldRoot.choose
  have xy := cs x oldRoot.choose_spec.choose
  have nroot := (gh_move_with_rud Z (.conj decode φ) back.1).mp
    (gh_move_read Z hw (ghRichOriginal φ) ⟨gh_move_rud_closed,decode_closed,cl⟩ back xy
      (back.2.2.1 q qy) (back.2.2.2.1 q qy)
      ((gh_move_with_rud Z (.conj decode φ) tt).mpr ⟨rt,(gh_move_pair_read φ).mpr ⟨root,test⟩⟩))
  obtain ⟨nr,both⟩ := nroot
  obtain ⟨nhit,npass⟩ := (gh_move_pair_read φ).mp both
  obtain ⟨δ,W,P,nf⟩ := (gh_cut_frames Z back.1 nr hw (back.2.2.1 w (cs w wc))).mp nhit
  obtain rfl := gh_move_height Z base nf
  obtain ⟨uw,dp,_,_⟩ := gh_hold_nested Z ty ry back.1 (back.1 Y yn) second nf
  have top : GhEchoElem Z w C T e := orig.2.2.2.2
  have ambient : GhEchoElem Z w N T h := back.2.2.2.2
  have leftTriangle := gh_echo_cone_triangle Z top
    (show GhEchoElem Z w C S i from one.2.2.2.2) (show GhEchoElem Z w S N f from le.2.2.2.2)
    ambient elem early lc comm
  exact ⟨N,h,f,g,k,W,P,nh,an,yn,back,le,ri,lc,gc,src,comm,leftTriangle,
    fun j old law => gh_echo_cone_triangle Z top (show GhEchoElem Z w C L j from old.2.2.2.2)
      (show GhEchoElem Z w L N g from ri.2.2.2.2) ambient elem law gc comm,nr,nf,npass,
    gh_hold_live_factor Z hw src backB orig comm rb tb rc nr rt tt base first nf globalFrame
      uw dp hv hb live⟩

#print axioms gh_hold_pivot_join_live

#print axioms gh_echo_pair_hull
#print axioms gh_hold_pivot_join
end UltimateL.Intro.RankMarker
