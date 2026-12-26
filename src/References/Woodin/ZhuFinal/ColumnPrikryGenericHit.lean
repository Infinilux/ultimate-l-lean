import ColumnPrikryHit
import YesMetaZFC.Model.Forcing.Extension.GenericSet
import UBRelativeDegreeMeasure
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Actual generic branch hits every ground large set. This does not assert
preservation of dependent choice, nor identify the forcing with pointed-tree forcing. -/
theorem prikry_generic_hits {w F X U P L : M.Domain} {G : M.Domain → Prop}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (O : Cond_order_d M P L P) (gen : Generic_d M P L P G)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q) :
    let E := extension_l M Z P L P G
    ∃ (ZE : E.Models ZF) (e : FullMap M E) (h : E.Domain),
      E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) h (e.map w) (e.map X) ∧
      ∀ A,M.mem A U → ∃ i x,M.mem i w ∧ M.mem x A ∧ Rd_entry_d (e.map i) (e.map x) h := by
  let E := extension_l M Z P L P G
  let ZE := preserves_zf_l O Z gen
  obtain ⟨b,bg⟩ := gen.inhabited
  obtain ⟨em,checks,full,inj⟩ := check_map_l O Z gen bg
  let e : FullMap M E := ⟨em,inj,full⟩
  obtain ⟨H,hr,_⟩ := gen.value_set_l Z O em (fun a=>
    (gval_check_map_l O Z gen bg em checks a (em a)).mpr rfl)
  have gr p : G p ↔ E.mem (e.map p) H := by
    exact ⟨fun h=>(hr (e.map p)).mpr ⟨p,h,rfl⟩,fun h=>by
      obtain ⟨q,gq,eq⟩ := (hr (e.map p)).mp h
      exact inj eq ▸ gq⟩
  have hh : E.MemberSubset H (e.map P) := by
    intro x xh
    obtain ⟨p,pg,rfl⟩ := (hr x).mp xh
    exact e.mem.mpr (gen.proper p pg).1
  have ge : Generic_d M P L P (fun p=>E.mem (e.map p) H) := by
    have eq : (fun p=>E.mem (e.map p) H)=G := funext fun p=>propext (gr p).symm
    rw [eq]; exact gen
  obtain ⟨o,oe,ow⟩ := hw.1.1
  have empty : ∀ a,¬ E.mem a (e.map o) := by
    intro a ha
    obtain ⟨z,zo,_⟩ := (e.full o a).mp ha
    exact oe z zo
  have trivial p t C (_ : E.mem (e.map p) H) (_ : KPair_d M p t C) :
      BitFit (M:=E) (e.map o) (e.map o) (e.map o) (e.map t) := by
    rintro i x ix
    exact iff_of_false (empty x) (fun ⟨q,_,qo⟩=>empty q qo)
  obtain ⟨h,hf,_,fits⟩ := mathias_generic_branch ZE Z e hw space ult pc order O hh ge trivial
  refine ⟨ZE,e,h,hf,?_⟩
  intro A au
  obtain ⟨D,dense,dr⟩ := prikry_hit_dense Z hw space ult pc order au
  obtain ⟨p,pg,pd⟩ := gen.meets b bg D (fun r rr=>dense.2 r rr.1 rr.2.1)
  obtain ⟨pp,t,C,pt,i,x,xa,ix⟩ := (dr p).mp pd
  obtain ⟨s,V,ps,st⟩ := (pc p).mp pp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pt ps
  obtain ⟨n,nw,tf⟩ := (space t).mp st.1
  have iw := (hw.isOrdinal K).transitive n nw i (tf.input_mem_of_pairMember ix)
  have sh := ((fits p t C pt st).mp ((gr p).mp pg)).1
  obtain ⟨a,ap,at'⟩ := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 i x t).mp ix
  exact ⟨i,x,iw,xa,a,ap,sh a at'⟩

#print axioms prikry_generic_hits
end UltimateL.RouteCol
