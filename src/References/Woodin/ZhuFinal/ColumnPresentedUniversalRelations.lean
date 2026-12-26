import ColumnPresentedUniversalRows
import UltimateL_WoodinGHNormSquareRelations
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w R θ η F : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w) (th : Theta I R θ)
def VpTernaryTest (w R θ : M.Domain) (h : M.Domain→M.Domain→M.Domain→Prop) : Prop :=
  ∀{p x y : M.Domain→M.Domain},GhRealName (M:=M) w p→GhRealName (M:=M) w x→GhRealName (M:=M) w y→
    GhPointclass Z w R θ (fun t=>h (p t) (x t) (y t))

set_predicate VpOrdinalRow / vp_ordinal_row_m (η B E) in M using Z,I := ⟪
  ∀i j,rd_entry0_sat_l(i,j,E)↔i∈η ∧ j∈η ∧ ∃ k∈B,GhLexSlot(η,i,j,k)⟫

include real ad dc th in
set_option maxHeartbeats 3000000 in
theorem vp_presented_universal_relations (ord : M.IsOrdinal η) (ne : ∃ i,M.mem i η)
    (fn : M.IsSetFunctionFromTo I F R η) (onto : M.IsSetSurjectiveOnto I F R η)
    (cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) η F)) :
    ∃ D X L,M.IsCartesianProduct I D η η ∧ M.IsPowerSetOf X D ∧
      M.IsSetFunctionFromTo I L R X ∧ M.IsSetSurjectiveOnto I L R X ∧
      VpTernaryTest Z w R θ (fun p x y=>∃E i j,Rd_entry_d p E L ∧ Rd_entry_d x i F ∧ Rd_entry_d y j F ∧ Rd_entry_d i j E) := by
  obtain ⟨δ,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I η ord
  have od := ZF.ordinalMultiplication_isOrdinal Z I ord ord mul
  obtain ⟨G,gf,go,gcmp,gread⟩ := gh_lex_square_norm Z real ad dc th ord ne mul fn onto @cmp
  obtain ⟨Y,H,pow,hf,ho,univ⟩ := vp_presented_universal_rows Z real ad dc th od gf go @gcmp
  obtainₛ D,prod := ⟪η × η⟫ using I
  obtainₛ X,pdx := ⟪𝒫(D)⟫
  have slot i j (ih : M.mem i η) (jh : M.mem j η) : ∃k,M.mem k δ∧GhLexSlot Z η i j k := by
    obtain ⟨b,bj,_⟩ := ZF.ordinalMultiplication_existsUnique Z I η (ord.mem jh)
    obtain ⟨k,ki,_⟩ := ZF.ordinalAddition_existsUnique Z I b (ord.mem ih)
    exact ⟨k,(ZF.ordinalMultiplication_mem_iff Z I ord ord mul).mpr ⟨j,jh,b,bj,i,ih,ki⟩,b,bj,ki⟩
  have rowExists B : ∃E,M.mem E X∧VpOrdinalRow Z η B E∧
      ∀E',M.mem E' X→VpOrdinalRow Z η B E'→E'=E := by
    obtainₛ E,_er,law := ⟪i,j ∈ η | ∃ k∈B,GhLexSlot(η,i,j,k)⟫ using I
    have ex : M.mem E X := pdx E |>.mpr (fun p pe=>by
      obtain ⟨i,j,ij⟩ := _er.1 p pe
      obtain ⟨ih,jh,_⟩ := (law i j).mp ⟨p,ij,pe⟩
      exact (prod _).mpr ⟨i,ih,j,jh,ij⟩)
    refine ⟨E,ex,law,?_⟩
    intro E' ep h
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pe
      obtain ⟨i,_,j,_,ij⟩ := (prod _).mp ((pdx _).mp ep _ pe)
      obtain ⟨q,qij,qe⟩ := (law _ _).mpr ((h _ _).mp ⟨p,ij,pe⟩)
      have eq := I.unique ij qij
      exact eq ▸ qe
    · intro pe
      obtain ⟨i,j,_,_,ij⟩ := (prod _).mp ((pdx _).mp ex _ pe)
      obtain ⟨q,qij,qe⟩ := (h _ _).mpr ((law _ _).mp ⟨p,ij,pe⟩)
      have eq := I.unique ij qij
      exact eq ▸ qe
  obtainₛ (point) L,lf,law := ⟪p∈R ↦ E∈X | E∈X∧∃ B,rd_entry0_sat_l(p,B,H)∧VpOrdinalRow(η,B,E)⟫ using I
  case total =>
    intro p pr
    obtain ⟨B,bY,pB⟩ := hf.2.2 p pr
    obtain ⟨E,eX,er,un⟩ := rowExists B
    exact ⟨E,eX,B,pB,er⟩
  case unique =>
    rintro p pr E E' ⟨ex,B,pB,er⟩ ⟨ex',B',pB',er'⟩
    obtain rfl := hf.1.2 _ _ _ pB pB'
    obtain ⟨u,_,_,un⟩ := rowExists B
    exact (un E ex er).trans (un E' ex' er').symm
  have lo : M.IsSetSurjectiveOnto I L R X := by
    intro E ex
    obtainₛ B,bread := ⟪k∈δ | ∃ i∈η,∃j∈η,GhLexSlot(η,i,j,k)∧rd_entry0_sat_l(i,j,E)⟫
    have by' := (pow B).mpr (fun k kb=>((bread k).mp kb).1)
    obtain ⟨p,pr,pB⟩ := ho B by'
    refine ⟨p,pr,(law _ _).mpr ⟨pr,ex,B,pB,?_⟩⟩
    intro i j
    constructor
    · intro ij
      obtain ⟨v,vij,ve⟩ := ij
      obtain ⟨a,ah,b,bh,vab⟩ := (prod _).mp ((pdx E).mp ex _ ve)
      obtain ⟨eq1,eq2⟩ := I.injective vij vab
      subst a;subst b
      obtain ⟨k,kd,sk⟩ := slot i j ah bh
      exact ⟨ah,bh,k,(bread _).mpr ⟨kd,i,ah,j,bh,sk,v,vij,ve⟩,sk⟩
    · rintro ⟨ih,jh,k,kb,⟨b,bj,ki⟩⟩
      obtain ⟨_,u,uh,v,vh,⟨c,cv,ku⟩,uv⟩ := (bread _).mp kb
      obtain ⟨rfl,rfl⟩ := ZF.ordinalMultiplication_block_coordinates_unique Z I ord ne
        (ord.mem jh) (ord.mem vh) bj cv ih uh ki ku
      exact uv
  refine ⟨D,X,L,prod,pdx,lf,lo,?_⟩
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  let body p x y := ∃t,M.mem t R∧GhSplit Z w t x y∧∃B k,Rd_entry_d p B H∧Rd_entry_d t k G∧M.mem k B
  intro p x y pn xn yn
  have test : GhPointclass Z w R θ (fun t=>body (p t) (x t) (y t)) := by
    apply gh_pc_ex Z real ad dc th co (body := fun t s=>GhSplit Z w s (x t) (y t)∧
      ∃B k,Rd_entry_d (p t) B H∧Rd_entry_d s k G∧M.mem k B)
    exact gh_pc_and Z real ad dc th
      (gh_pc_split Z real ad dc th co spl (gh_pc_unconditional_top Z real ad dc th)
        co.2.1 (gh_real_comp Z real xn co.1) (gh_real_comp Z real yn co.1))
      (univ (gh_real_comp Z real pn co.1) co.2.1)
  apply gh_pc_congr Z test
  intro t tf
  have rr {u} (uf : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K uf)
  have pr := rr (pn.2.2 _ tf)
  have xr := rr (xn.2.2 _ tf)
  have yr := rr (yn.2.2 _ tf)
  obtain ⟨E,ex,pE⟩ := lf.2.2 _ pr
  obtain ⟨B,pB,er⟩ := ((law _ _).mp pE).2.2
  obtain ⟨i,ih,xi⟩ := fn.2.2 _ xr
  obtain ⟨j,jh,yj⟩ := fn.2.2 _ yr
  constructor
  · rintro ⟨s,sr,sp,B',k,pB',sk,kb⟩
    obtain rfl := hf.1.2 _ _ _ pB pB'
    obtain ⟨_,u,_,v,_,sp',a,_,b,_,ua,vb,slot'⟩ := (gread _ _).mp sk
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 sp sp'
    obtain rfl := fn.1.2 _ _ _ xi ua
    obtain rfl := fn.1.2 _ _ _ yj vb
    exact ⟨E,i,j,pE,xi,yj,(er i j).mpr ⟨ih,jh,k,kb,slot'⟩⟩
  · rintro ⟨E',a,b,pE',xa,yb,ab⟩
    obtain rfl := lf.1.2 _ _ _ pE pE'
    obtain rfl := fn.1.2 _ _ _ xi xa
    obtain rfl := fn.1.2 _ _ _ yj yb
    obtain ⟨_,_,k,kb,sk⟩ := (er i j).mp ab
    obtain ⟨s,sr,sp⟩ := gh_split_pair Z real xr yr
    exact ⟨s,sr,sp,B,k,pB,(gread _ _).mpr ⟨sr,_,xr,_,yr,sp,i,ih,j,jh,xi,yj,sk⟩,kb⟩
#print axioms vp_presented_universal_relations
end UltimateL.RouteCol
