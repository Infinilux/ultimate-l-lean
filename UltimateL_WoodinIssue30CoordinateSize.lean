import UltimateL_WoodinIssue30OneCoordinate
/-!
# Cardinal initial segments are invariant under every order automorphism

The injection between the two rows is a set of the ground model.
An external comparison of their sizes would not suffice.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Symmetric
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {w δ K P R F i j x y p q a b d c κ A B S : M.Domain}


set_predicate Link / link_m (F i j x y) in M using Z.1 :=
  ⟪∃ p q, Point(i,x,p) ∧ Point(j,y,q) ∧ rd_entry0_sat_l(p,q,F)⟫

include Z in
theorem Link.unique (auto : Aut_d M P R P F) {v : M.Domain}
    (u : Link (M:=M) F i j x y) (w : Link (M:=M) F i j x v) : y = v := by
  obtain ⟨p,q,h,g,e⟩ := u
  obtain ⟨p',q',h',g',e'⟩ := w
  obtain rfl := h.unique Z h'
  obtain rfl := auto.functional _ _ _ e e'
  exact (g.read Z (g'.entry Z)).2

include Z in
theorem Link.inj (auto : Aut_d M P R P F) {v : M.Domain}
    (u : Link (M:=M) F i j x y) (w : Link (M:=M) F i j v y) : x = v := by
  obtain ⟨p,q,h,g,e⟩ := u
  obtain ⟨p',q',h',g',e'⟩ := w
  obtain rfl := g.unique Z g'
  obtain rfl := auto.injective _ _ _ e e'
  exact (h.read Z (h'.entry Z)).2

variable (L : Levy Z w δ K P R) (hw : M.IsOmega w) (od : M.IsOrdinal δ)
include Z L hw od

theorem coordinate_size (auto : Aut_d M P R P F) (pq : Entry_d M p q F)
    (px : Point (M:=M) i x p) (qy : Point (M:=M) j y q)
    {n m : M.Domain} (ia : KPair_d M i a n) (jb : KPair_d M j b m) :
    M.CardinalLessOrEqual I a b := by
  obtain ⟨a',ad,n',nw,i',_⟩ := ((L.conditions p).mp (auto.domain _ _ pq).1).2 _ _ (px.entry Z)
  obtain ⟨rfl,rfl⟩ := I.injective ia i'
  obtainₛ (point) D,fn,law := ⟪u ∈ a ↦ v ∈ b | Link(F,i,j,u,v)⟫ using I
  case value =>
    intro u hu
    obtain ⟨r,hr,pr⟩ := make_point Z L hw od ad nw ia hu
    obtain ⟨s,rs⟩ := auto.total _ hr
    obtain ⟨j',v,ps⟩ := mapped_point Z L auto rs pr
    obtain rfl := same_coordinate Z L hw auto pq rs px pr qy ps
    obtain ⟨b',_,m',_,j'',vb⟩ := ((L.conditions s).mp (auto.domain _ _ rs).2).2 _ _ (ps.entry Z)
    obtain ⟨rfl,rfl⟩ := I.injective jb j''
    have l : Link (M:=M) F i j u v := ⟨r,s,pr,ps,rs⟩
    exact ⟨v,vb,l,fun _ l' => l.unique Z auto l'⟩
  exact ⟨D,fn,fun u v w uw vw => Link.inj Z auto ((law _ _).mp uw).2 ((law _ _).mp vw).2⟩

theorem prefix_forward (small : Levy Z w κ A B S) (card : M.IsCardinal I κ)
    (kd : M.mem κ δ) (auto : Aut_d M P R P F) (pq : Entry_d M p q F)
    (hp : M.mem p B) : M.mem q B := by
  have hq := (auto.domain _ _ pq).2
  obtain ⟨G,inv,back⟩ := aut_inverse_l Z auto
  have low : LevyValues w κ q := by
    intro j y jy
    obtain ⟨b,bd,m,mw,jb,yb⟩ := ((L.conditions q).mp hq).2 _ _ jy
    obtain ⟨r,hr,one,sub⟩ := at_entry Z L hq jy
    obtain ⟨s,sr⟩ := auto.onto _ hr
    have ps := (auto.order _ _ _ _ pq sr).mpr ((L.order _ _).mpr ⟨hq,hr,sub⟩)
    have hs := shrink Z small hp (((L.order _ _).mp ps).2.2)
    obtain ⟨i,x,two⟩ := mapped_point Z L inv ((back _ _).mpr sr) one
    obtain ⟨a,ak,n,_,ia,_⟩ := ((small.conditions s).mp hs).2 _ _ (two.entry Z)
    have ba := coordinate_size Z L hw od inv ((back _ _).mpr sr) one two jb ia
    have bk : M.mem b κ := by
      apply Classical.byContradiction
      intro no
      have le : M.MemberSubset κ b := by
        rcases od.2.linear.compare κ kd b bd with e|lt|gt
        · exact fun z hz => (e z).mp hz
        · exact (od.mem bd).transitive _ lt
        · exact (no gt).elim
      obtain ⟨_,incl⟩ := ZF.exists_inclusionInjection Z I le
      obtain ⟨_,size⟩ := ba
      exact ZF.cardinal_not_le_member_l I Z card ak (ZF.exists_compositionInjection Z I incl size)
    exact ⟨b,bk,m,mw,jb,yb⟩
  obtain ⟨⟨⟨fn,_⟩,fin⟩,_⟩ := (L.conditions q).mp hq
  refine (small.conditions q).mpr ⟨⟨⟨fn,?_⟩,fin⟩,low⟩
  intro j y jy
  obtain ⟨b,bk,m,mw,jb,yb⟩ := low _ _ jy
  exact ⟨(small.positions _).mpr ⟨b,bk,m,mw,jb⟩,card.1.transitive _ bk _ yb⟩

theorem prefix_stable (small : Levy Z w κ A B S) (card : M.IsCardinal I κ)
    (kd : M.mem κ δ) (auto : Aut_d M P R P F) (pq : Entry_d M p q F) :
    M.mem p B ↔ M.mem q B := by
  obtain ⟨G,inv,back⟩ := aut_inverse_l Z auto
  exact ⟨prefix_forward Z L hw od small card kd auto pq,
    prefix_forward Z L hw od small card kd inv ((back _ _).mpr pq)⟩

#print axioms coordinate_size
#print axioms prefix_stable
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
