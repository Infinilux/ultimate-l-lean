import UltimateL_WoodinIssue30ProjectStream
/-!
# Issue 30: lift the synchronized finite test to the actual ground charts

The two finite words are checked only when both ends are visible.
We recover order preservation on the full predecessors by taking
one later cut for the four relevant addresses, not by assuming a
bijection on equally long finite initial segments.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


private theorem issue30_lift_slot {w n h A R F r t a d x p J W V z i : M.Domain}
    (frame : Issue30Frame Z w A R F) (node : Issue30Node Z h A R F r n t)
    (pack : Issue30Pack (M:=M) t x p J W V) (label : Entry_d M a z V) (digit : Entry_d M d i z) :
    Structure.IsRestrictionOf I x h n ∧
    (∀ j, M.mem j n → ∀ k, M.mem k n → (Entry_d M j k W ↔ Entry_d M j k R)) ∧
    ∃ y, Entry_d M a y F ∧ Entry_d M d i y := by
  obtain ⟨c,b,e,x',p',J',W',V',k₁,k₂,k₃,k₄,fx,_,law,_,wr,_,_,lift⟩ := node
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj pack
    (show Issue30Pack (M:=M) t x' p' J' W' V' from ⟨c,b,e,k₁,k₂,k₃,k₄⟩)
  obtain ⟨y,ay,zy⟩ := lift a z label
  refine ⟨fx,?_,y,ay,((zy.2 d i).mp digit).2⟩
  intro j nj k nk
  constructor
  · exact fun h => ((wr j k).mp h).2.2
  · intro jk
    obtain ⟨ja,ka⟩ := frame.2.2.1 _ _ jk
    exact (wr j k).mpr ⟨(law j).mpr ⟨nj,ja⟩,(law k).mpr ⟨nk,ka⟩,jk⟩

structure Issue30Conflict (a b h g R F T D U V n : M.Domain) : Prop where
  reals : ∀ i, M.mem i n → ∀ j, Entry_d M i j h ↔ Entry_d M i j g
  aligned : Issue30Align (M:=M) n a b R T U V
  differ : ∃ z y, Entry_d M a z F ∧ Entry_d M b y D ∧ z ≠ y

set_option maxHeartbeats 600000 in
theorem issue30_lift_clash {w n h A R F r t g B T D q s a b d u v U V : M.Domain}
    (fl : Issue30Frame Z w A R F) (fr : Issue30Frame Z w B T D)
    (left : Issue30Node Z h A R F r n t) (right : Issue30Node Z g B T D q n s)
    (cu : Structure.IsRestrictionOf I u U n) (cv : Structure.IsRestrictionOf I v V n)
    (clash : Issue30Clash (M:=M) a b d n t s u v) :
    Issue30Conflict (M:=M) a b h g R F T D U V n := by
  obtain ⟨na,nb,_,_,_,x,p,J,W,L,p',K,Y,P,z,y,i,j,pt,ps,_,_,_,_,_,az,by',di,dj,ne,ok⟩ := clash
  obtain ⟨xh,wr,z',az',di'⟩ := issue30_lift_slot Z fl left pt az di
  obtain ⟨xg,yt,y',by'',dj'⟩ := issue30_lift_slot Z fr right ps by' dj
  have ud k (kn : M.mem k n) l : Entry_d M k l u ↔ Entry_d M k l U :=
    ⟨fun kl => ((cu.2 _ _).mp kl).2,fun kl => (cu.2 _ _).mpr ⟨kn,kl⟩⟩
  have vd k (kn : M.mem k n) l : Entry_d M k l v ↔ Entry_d M k l V :=
    ⟨fun kl => ((cv.2 _ _).mp kl).2,fun kl => (cv.2 _ _).mpr ⟨kn,kl⟩⟩
  refine ⟨?_,⟨?_,?_⟩,z',y',az',by'',?_⟩
  · intro k kn l
    exact ⟨fun h => ((xg.2 _ _).mp ((xh.2 _ _).mpr ⟨kn,h⟩)).2,
      fun h => ((xh.2 _ _).mp ((xg.2 _ _).mpr ⟨kn,h⟩)).2⟩
  · intro k kn l ln'
    exact (and_congr (wr k kn a na) (ud k kn l)).symm.trans ((ok.1 k kn l ln').trans
      (and_congr (yt l ln' b nb) (vd l ln' k)))
  · intro k kn l ln' o on' p'' pn ka kl oa op
    exact (wr k kn o on').symm.trans ((ok.2 k kn l ln' o on' p'' pn
      ((wr k kn a na).mpr ka) ((ud k kn l).mpr kl)
      ((wr o on' a na).mpr oa) ((ud o on' p'').mpr op)).trans (yt l ln' p'' pn))
  · intro eq
    subst y'
    exact ne ((fl.2.2.2.2.2.2.2.2 a z' az').1.2 d i j di' dj')

include Z in
theorem issue30_full_conflict {w a b h g R F T D U V : M.Domain}
    (hw : M.IsOmega w) (aw : M.mem a w)
    (fh : Structure.IsSetFunctionFromTo I h w w) (fg : Structure.IsSetFunctionFromTo I g w w)
    (rows : ∀ i, M.mem i w → ∃ n, M.mem n w ∧ M.mem i n ∧
      Issue30Conflict (M:=M) a b h g R F T D U V n) :
    h = g ∧ Issue30Align (M:=M) w a b R T U V ∧
      ∃ z y, Entry_d M a z F ∧ Entry_d M b y D ∧ z ≠ y := by
  obtain ⟨_,_,_,one⟩ := rows a aw
  refine ⟨?_,⟨?_,?_⟩,one.differ⟩
  · apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 fh.1.1 fg.1.1
    intro i j
    have same (iw : M.mem i w) : Entry_d M i j h ↔ Entry_d M i j g := by
      obtain ⟨_,_,ni,row⟩ := rows i iw
      exact row.reals i ni j
    exact ⟨fun hit => (same (fh.input_mem_of_pairMember hit)).mp hit,
           fun hit => (same (fg.input_mem_of_pairMember hit)).mpr hit⟩
  · intro i iw j jw
    obtain ⟨k,kw,ij⟩ := issue30_nat_join Z hw iw jw
    obtain ⟨n,nw,nk,row⟩ := rows k kw
    obtain ⟨ni,nj⟩ := ij n nw nk
    exact row.aligned.1 i ni j nj
  · intro i iw j jw l lw r rw
    obtain ⟨k,kw,ij⟩ := issue30_nat_join Z hw iw jw
    obtain ⟨s,sw,lr⟩ := issue30_nat_join Z hw lw rw
    obtain ⟨m,mw,ks⟩ := issue30_nat_join Z hw kw sw
    obtain ⟨n,nw,nm,row⟩ := rows m mw
    obtain ⟨nk,ns⟩ := ks n nw nm
    obtain ⟨ni,nj⟩ := ij n nw nk
    obtain ⟨nl,nr⟩ := lr n nw ns
    exact row.aligned.2 i ni j nj l nl r nr

#print axioms issue30_lift_clash
#print axioms issue30_full_conflict
end UltimateL.Intro.WeakCollapse
