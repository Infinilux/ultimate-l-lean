import UltimateL_WoodinIssue30IndexMatch
/-!
# Issue 30: transport real-coded orders and marked positions by full maps
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

theorem issue30_relation_image {R : M.Domain} (rel : Structure.IsSetRelation I R) :
    Structure.IsSetRelation J (k.map R) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := (k.full R p).mp hp
  obtain ⟨i,j,code⟩ := rel _ hq
  exact ⟨k.map i,k.map j,image_kpair_l k.map k.full code⟩

theorem issue30_graph_image {A F : M.Domain} (fn : Structure.IsSetFunction I F)
    (dom : Structure.IsDomainOf I A F) :
    Structure.IsSetFunction J (k.map F) ∧ Structure.IsDomainOf J (k.map A) (k.map F) := by
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have pull := @image_entry_pull_l M N (ZF.modelsKP Z) ZN.1 k.map k.inj k.full
  refine ⟨⟨issue30_relation_image Z ZN k fn.1,?_⟩,?_⟩
  · intro x y z xy xz
    obtain ⟨i,j,ij,rfl,rfl⟩ := pull xy
    obtain ⟨l,m,lm,li,rfl⟩ := pull xz
    obtain rfl := k.inj li
    exact congrArg k.map (fn.2 _ _ _ ij lm)
  · intro x
    constructor
    · intro xa
      obtain ⟨i,ia,rfl⟩ := (k.full _ _).mp xa
      obtain ⟨j,ij⟩ := (dom i).mp ia
      exact ⟨k.map j,(edge _ _ _).mp ij⟩
    · rintro ⟨y,xy⟩
      obtain ⟨i,j,ij,rfl,rfl⟩ := pull xy
      exact k.mem.mpr ((dom _).mpr ⟨j,ij⟩)

theorem issue30_plate_image {w n A R F : M.Domain} (plate : Issue30Plate Z w n A R F) :
    Issue30Plate ZN (k.map w) (k.map n) (k.map A) (k.map R) (k.map F) := by
  obtain ⟨sub,rel,bound,ir,lin,tr,fn,dom,label⟩ := plate
  obtain ⟨ff,df⟩ := issue30_graph_image Z ZN k fn dom
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have pull := @image_entry_pull_l M N (ZF.modelsKP Z) ZN.1 k.map k.inj k.full
  refine ⟨(image_subset_iff_l k.map k.inj k.full).mpr sub,issue30_relation_image Z ZN k rel,
    ?_,?_,?_,?_,ff,df,?_⟩
  · intro i j ij
    obtain ⟨x,y,xy,rfl,rfl⟩ := pull ij
    exact ⟨k.mem.mpr (bound _ _ xy).1,k.mem.mpr (bound _ _ xy).2⟩
  · intro i ia ii
    obtain ⟨x,xa,rfl⟩ := (k.full _ _).mp ia
    exact ir _ xa ((edge _ _ _).mpr ii)
  · intro i ia j ja
    obtain ⟨x,xa,rfl⟩ := (k.full _ _).mp ia
    obtain ⟨y,ya,rfl⟩ := (k.full _ _).mp ja
    rcases lin x xa y ya with eq|xy|yx
    · exact .inl (congrArg _ eq)
    · exact .inr (.inl ((edge _ _ _).mp xy))
    · exact .inr (.inr ((edge _ _ _).mp yx))
  · intro i ia j ja l la ij jl
    obtain ⟨x,xa,rfl⟩ := (k.full _ _).mp ia
    obtain ⟨y,ya,rfl⟩ := (k.full _ _).mp ja
    obtain ⟨z,za,rfl⟩ := (k.full _ _).mp la
    exact (edge _ _ _).mp (tr x xa y ya z za ((edge _ _ _).mpr ij) ((edge _ _ _).mpr jl))
  · intro i j ij
    obtain ⟨x,y,xy,rfl,rfl⟩ := pull ij
    exact image_function_l k.map k.inj k.full (label _ _ xy)

theorem issue30_frame_image {w A R F : M.Domain} (frame : Issue30Frame Z w A R F) :
    Issue30Frame ZN (k.map w) (k.map A) (k.map R) (k.map F) :=
  issue30_plate_image Z ZN k (w:=w) (n:=w) frame

theorem issue30_index_image {A R ξ a : M.Domain} (index : Issue30Index Z A R ξ a) :
    Issue30Index ZN (k.map A) (k.map R) (k.map ξ) (k.map a) := by
  obtain ⟨ox,δ,f,su,fn,top,pred⟩ := index
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  have ord := image_ordinal_l k.map k.inj k.full Z.1
    (fun _ ne => KP.mem_minimal_exists_d (ZF.modelsKP ZN) ne) ox
  refine ⟨ord,k.map δ,k.map f,image_successor_l k.map k.inj k.full (hEN:=ZN.1) Z.1 su,
    image_function_l k.map k.inj k.full fn,(edge _ _ _).mp top,?_⟩
  intro i id' x xa ix j ja
  obtain ⟨m,md,rfl⟩ := (k.full _ _).mp id'
  obtain ⟨u,ua,rfl⟩ := (k.full _ _).mp xa
  obtain ⟨v,va,rfl⟩ := (k.full _ _).mp ja
  apply (edge _ _ _).symm.trans
  apply (pred m md u ua ((edge _ _ _).mpr ix) v va).trans
  constructor
  · rintro ⟨l,lm,lv⟩
    exact ⟨k.map l,k.mem.mpr lm,(edge _ _ _).mp lv⟩
  · rintro ⟨l,lm,lv⟩
    obtain ⟨t,tm,rfl⟩ := (k.full _ _).mp lm
    exact ⟨t,tm,(edge _ _ _).mpr lv⟩

#print axioms issue30_frame_image
#print axioms issue30_index_image
end UltimateL.Intro.WeakCollapse
