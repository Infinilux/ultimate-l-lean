import UltimateL_WoodinIssue30FencePull
/-!
# Issue 30: pull finite typing and prefix closure to the bounded ground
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

theorem issue30_relation_pullback {R : M.Domain} (rel : Structure.IsSetRelation J (k.map R)) :
    Structure.IsSetRelation I R := by
  intro p hp
  obtain ⟨a,b,code⟩ := rel _ (k.mem.mpr hp)
  obtain ⟨i,j,c,_⟩ := image_kpair_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full code
  exact ⟨i,j,c⟩

theorem issue30_graph_pull {A F : M.Domain} (fn : Structure.IsSetFunction J (k.map F))
    (dom : Structure.IsDomainOf J (k.map A) (k.map F)) :
    Structure.IsSetFunction I F ∧ Structure.IsDomainOf I A F := by
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  refine ⟨⟨issue30_relation_pullback Z ZN k fn.1,?_⟩,?_⟩
  · intro x y z xy xz
    exact k.inj (fn.2 _ _ _ ((edge _ _ _).mp xy) ((edge _ _ _).mp xz))
  · intro x
    constructor
    · intro xa
      obtain ⟨y,xy⟩ := (dom _).mp (k.mem.mpr xa)
      obtain ⟨i,j,ij,eq,_⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full xy
      exact ⟨j,k.inj eq ▸ ij⟩
    · rintro ⟨y,xy⟩
      exact k.mem.mp ((dom _).mpr ⟨k.map y,(edge _ _ _).mp xy⟩)

theorem issue30_function_pull {A B F : M.Domain}
    (fn : Structure.IsSetFunctionFromTo J (k.map F) (k.map A) (k.map B)) :
    Structure.IsSetFunctionFromTo I F A B := by
  obtain ⟨ff,df⟩ := issue30_graph_pull Z ZN k fn.1 fn.2.1
  refine ⟨ff,df,?_⟩
  intro x xa
  obtain ⟨y,yb,xy⟩ := fn.2.2 _ (k.mem.mpr xa)
  obtain ⟨b,bb,rfl⟩ := (k.full _ _).mp yb
  exact ⟨b,bb,(image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z))
    ZN.1 x b F).mpr xy⟩

theorem issue30_plate_pull {w n A R F : M.Domain}
    (plate : Issue30Plate ZN (k.map w) (k.map n) (k.map A) (k.map R) (k.map F)) :
    Issue30Plate Z w n A R F := by
  obtain ⟨sub,rel,bound,ir,lin,tr,fn,dom,label⟩ := plate
  obtain ⟨ff,df⟩ := issue30_graph_pull Z ZN k fn dom
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  refine ⟨(image_subset_iff_l k.map k.inj k.full).mp sub,issue30_relation_pullback Z ZN k rel,
    ?_,?_,?_,?_,ff,df,?_⟩
  · intro i j ij
    obtain ⟨a,b⟩ := bound _ _ ((edge _ _ _).mp ij)
    exact ⟨k.mem.mp a,k.mem.mp b⟩
  · exact fun i ia ii => ir _ (k.mem.mpr ia) ((edge _ _ _).mp ii)
  · intro i ia j ja
    rcases lin _ (k.mem.mpr ia) _ (k.mem.mpr ja) with eq|xy|yx
    · exact .inl (k.inj eq)
    · exact .inr (.inl ((edge _ _ _).mpr xy))
    · exact .inr (.inr ((edge _ _ _).mpr yx))
  · intro i ia j ja l la ij jl
    exact (edge _ _ _).mpr (tr _ (k.mem.mpr ia) _ (k.mem.mpr ja) _ (k.mem.mpr la)
      ((edge _ _ _).mp ij) ((edge _ _ _).mp jl))
  · exact fun i j ij => issue30_function_pull Z ZN k (label _ _ ((edge _ _ _).mp ij))

theorem issue30_typed_pull {w S : M.Domain}
    (typed : Issue30Typed ZN (k.map w) (k.map S)) :
    Issue30Typed Z w S := by
  intro t ts n nw x r A R F pack width
  obtain ⟨fx,fr,dr,ord,plate⟩ := typed _ (k.mem.mpr ts) _ (k.mem.mpr nw) _ _ _ _ _
    (issue30_pack_image k pack) (issue30_width_image Z ZN k width)
  obtain ⟨f,d⟩ := issue30_graph_pull Z ZN k fr dr
  refine ⟨issue30_function_pull Z ZN k fx,f,d,?_,issue30_plate_pull Z ZN k plate⟩
  intro i α ia
  apply (KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZN) k.map k.inj k.full).mpr
  exact ord _ _ ((image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z))
    ZN.1 i α r).mp ia)

include Z ZN in
theorem issue30_closed_pull {w S : M.Domain}
    (closed : Issue30Closed (M:=N) (k.map w) (k.map S)) :
    Issue30Closed (M:=M) w S := by
  intro m mw s ss ms n nm
  obtain ⟨t,ts,jt,step⟩ := closed _ (k.mem.mpr mw) _ (k.mem.mpr ss)
    (issue30_level_image Z ZN k ms) _ (k.mem.mpr nm)
  obtain ⟨u,us,rfl⟩ := (k.full _ _).mp ts
  exact ⟨u,us,issue30_level_pull Z ZN k jt,issue30_extends_pull Z ZN k step⟩

#print axioms issue30_typed_pull
#print axioms issue30_closed_pull
end UltimateL.Intro.WeakCollapse
