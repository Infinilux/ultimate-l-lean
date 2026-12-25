import UltimateL_WoodinIssue30Slices
/-!
# Issue 30: the order at the limit of a coherent column

Activation and comparison are decided once both addresses have
appeared. Linearity is checked using common cuts; well-foundedness
will only be used for the completed ground S-projection.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


structure Issue30Acts (w H A : M.Domain) : Prop where
  bound : M.MemberSubset A w
  law : ∀ n x r J W V, Issue30Slice (M:=M) H n x r J W V →
    ∀ i, M.mem i J ↔ M.mem i n ∧ M.mem i A

structure Issue30Links (H A R : M.Domain) : Prop where
  rel : Structure.IsSetRelation I R
  bound : ∀ i j, Entry_d M i j R → M.mem i A ∧ M.mem j A
  irref : ∀ i, M.mem i A → ¬ Entry_d M i i R
  linear : ∀ i, M.mem i A → ∀ j, M.mem j A → i = j ∨ Entry_d M i j R ∨ Entry_d M j i R
  trans : ∀ i, M.mem i A → ∀ j, M.mem j A → ∀ k, M.mem k A →
    Entry_d M i j R → Entry_d M j k R → Entry_d M i k R
  law : ∀ n x r J W V, Issue30Slice (M:=M) H n x r J W V →
    ∀ i j, Entry_d M i j W ↔ M.mem i J ∧ M.mem j J ∧ Entry_d M i j R

section
variable {w S H : M.Domain} (hw : M.IsOmega w) (C : Issue30Column Z w S H)
include hw C

theorem issue30_act_set : ∃ A, Issue30Acts (M:=M) w H A := by
  obtainₛ A, read := ⟪i ∈ w | ∃ n x r J W V, Issue30Slice(H,n,x,r,J,W,V) ∧ i ∈ J⟫
  refine ⟨A,fun i ia => ((read i).mp ia).1,?_⟩
  intro n x r J W V row i
  obtain ⟨nw,_,_,_,_,sub,_⟩ := issue30_slice_info Z C row
  constructor
  · intro ij
    have ni := sub i ij
    exact ⟨ni,(read i).mpr ⟨(hw.isOrdinal (ZF.modelsKP Z)).transitive n nw i ni,
      n,x,r,J,W,V,row,ij⟩⟩
  · rintro ⟨ni,ia⟩
    obtain ⟨_,m,y,s,B,T,D,row',ib⟩ := (read i).mp ia
    obtain ⟨mw,_,_,_,_,bs,_⟩ := issue30_slice_info Z C row'
    rcases issue30_nat_sub Z hw nw mw with nm|mn
    · exact ((issue30_slice_extend Z C row row' nm).2.2.1 i ni).mpr ib
    · exact ((issue30_slice_extend Z C row' row mn).2.2.1 i (bs i ib)).mp ib

theorem issue30_three {i j k : M.Domain} (iw : M.mem i w) (jw : M.mem j w) (kw : M.mem k w) :
    ∃ n x r A R F, Issue30Slice (M:=M) H n x r A R F ∧ M.mem i n ∧ M.mem j n ∧ M.mem k n := by
  obtain ⟨l,lw,ij⟩ := issue30_nat_join Z hw iw jw
  obtain ⟨o,ow,lk⟩ := issue30_nat_join Z hw lw kw
  obtain ⟨n,x,r,A,R,F,no,row⟩ := issue30_slice_above Z C ow
  have nw := (issue30_slice_info Z C row).1
  obtain ⟨nl,nk⟩ := lk _ nw no
  exact ⟨n,x,r,A,R,F,row,(ij _ nw nl).1,(ij _ nw nl).2,nk⟩

theorem issue30_link_set {A : M.Domain} (acts : Issue30Acts (M:=M) w H A) :
    ∃ R, Issue30Links Z H A R := by
  obtainₛ R, rel, read := ⟪i, j ∈ A | ∃ n x r J W V, Issue30Slice(H,n,x,r,J,W,V) ∧
    entry_sat_l(i,j,W)⟫ using I
  have law (n x r J W V) (row : Issue30Slice (M:=M) H n x r J W V) (i j) :
      Entry_d M i j W ↔ M.mem i J ∧ M.mem j J ∧ Entry_d M i j R := by
    obtain ⟨nw,_,_,_,_,sub,_,ends,_⟩ := issue30_slice_info Z C row
    have aa := acts.law _ _ _ _ _ _ row
    constructor
    · intro ij
      obtain ⟨ii,jj⟩ := ends _ _ ij
      exact ⟨ii,jj,(read i j).mpr ⟨((aa i).mp ii).2,((aa j).mp jj).2,n,x,r,J,W,V,row,ij⟩⟩
    · rintro ⟨ii,jj,ij⟩
      obtain ⟨_,_,m,y,s,B,T,D,row',ij'⟩ := (read i j).mp ij
      obtain ⟨mw,_,_,_,_,bs,_,ends',_⟩ := issue30_slice_info Z C row'
      rcases issue30_nat_sub Z hw nw mw with nm|mn
      · exact ((issue30_slice_extend Z C row row' nm).2.2.2.1 i (sub i ii) j (sub j jj)).mpr ij'
      · obtain ⟨ib,jb⟩ := ends' _ _ ij'
        exact ((issue30_slice_extend Z C row' row mn).2.2.2.1 i (bs i ib) j (bs j jb)).mp ij'
  refine ⟨R,rel.1,fun i j ij => ⟨((read _ _).mp ij).1,((read _ _).mp ij).2.1⟩,?_,?_,?_,law⟩
  · intro i _ ii
    obtain ⟨_,_,n,x,r,J,W,V,row,ii'⟩ := (read i i).mp ii
    obtain ⟨_,_,_,_,_,_,_,ends,irref,_⟩ := issue30_slice_info Z C row
    exact irref i (ends i i ii').1 ii'
  · intro i ia j ja
    obtain ⟨n,x,r,J,W,V,row,ni,nj,_⟩ :=
      issue30_three Z hw C (acts.bound _ ia) (acts.bound _ ja) (acts.bound _ ia)
    obtain ⟨_,_,_,_,_,_,_,_,_,lin,_⟩ := issue30_slice_info Z C row
    have aa := acts.law _ _ _ _ _ _ row
    have rr := law _ _ _ _ _ _ row
    rcases lin i ((aa i).mpr ⟨ni,ia⟩) j ((aa j).mpr ⟨nj,ja⟩) with eq|ij|ji
    · exact .inl eq
    · exact .inr (.inl (((rr _ _).mp ij).2.2))
    · exact .inr (.inr (((rr _ _).mp ji).2.2))
  · intro i ia j ja k ka ij jk
    obtain ⟨n,x,r,J,W,V,row,ni,nj,nk⟩ :=
      issue30_three Z hw C (acts.bound _ ia) (acts.bound _ ja) (acts.bound _ ka)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,tr,_⟩ := issue30_slice_info Z C row
    have aa := acts.law _ _ _ _ _ _ row
    have rr := law _ _ _ _ _ _ row
    have ii := (aa i).mpr ⟨ni,ia⟩
    have jj := (aa j).mpr ⟨nj,ja⟩
    have kk := (aa k).mpr ⟨nk,ka⟩
    exact ((rr i k).mp (tr i ii j jj k kk ((rr i j).mpr ⟨ii,jj,ij⟩)
      ((rr j k).mpr ⟨jj,kk,jk⟩))).2.2
end

#print axioms issue30_act_set
#print axioms issue30_link_set
end UltimateL.Intro.WeakCollapse
