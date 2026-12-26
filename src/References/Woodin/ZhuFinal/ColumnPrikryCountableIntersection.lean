import ColumnPrikryFormula
import YesMetaZFC.SetTheory.Filter.Countable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate PrikryIntersection / prikryIntersection_m (w X g B) in M :=
  ⟪∀ x,x ∈ B ↔ x ∈ X ∧ ∀ i ∈ w,∀ A,rd_entry0_sat_l(i,A,g) → x ∈ A⟫

include Z in
theorem cc_intersection_in_filter {w X U g B : M.Domain}
    (ult : Maximal_d (ℳ:=M) X U) (cc : FilterZF.Cc_d w X U)
    (fn : M.IsSetFunctionFromTo J g w U) (inter : PrikryIntersection (M:=M) w X g B) :
    M.mem B U := by
  obtain ⟨P,pw⟩ := ZF.exists_powerSet Z X
  obtainₛ C,cr := ⟪x ∈ X | x ∉ B⟫
  rcases maximal_decides_d K pw ult (fun x xb=>((inter x).mp xb).1) cr with bu|cu
  · exact bu
  · obtainₛ (point) f,ff,fr := ⟪i ∈ w ↦ T ∈ U |
      ∃ A,rd_entry0_sat_l(i,A,g) ∧ ∀ x,x ∈ T ↔ x ∈ C ∧ x ∈ A⟫ using J
    case value =>
      intro i iw
      obtain ⟨A,au,ia⟩ := fn.2.2 i iw
      obtainₛ T,tr := ⟪x ∈ C | x ∈ A⟫
      obtain ⟨D,du,dc,da⟩ := ult.1.2.2.2 C A cu au
      have tu := ult.1.2.2.1 D T du (fun x xd=>(tr x).mpr ⟨dc x xd,da x xd⟩)
        (fun x xt=>((cr x).mp ((tr x).mp xt).1).1)
      refine ⟨T,tu,⟨A,ia,tr⟩,?_⟩
      intro V hv
      obtain ⟨A',ia',vr⟩ := hv
      obtain rfl := fn.1.2 _ _ _ ia ia'
      exact Z.1.eq_of_same_members T V (fun x=>(tr x).trans (vr x).symm)
    obtain ⟨x,xx,h⟩ := cc f (fn0_of_function_l K ff)
    have xb : M.mem x B := (inter x).mpr ⟨xx,fun i iw A ia=>by
      obtain ⟨T,tu,it⟩ := ff.2.2 i iw
      obtain ⟨A',ia',tr⟩ := ((fr i T).mp it).2
      obtain rfl := fn.1.2 _ _ _ ia ia'
      exact ((tr x).mp (h i T iw it)).2⟩
    -- If w were empty, B=X already; in the general statement the
    -- actual sequence must have at least one index.
    by_cases ne : ∃ i,M.mem i w
    · obtain ⟨i,iw⟩ := ne
      obtain ⟨T,tu,it⟩ := ff.2.2 i iw
      obtain ⟨A,ia,tr⟩ := ((fr i T).mp it).2
      exact (((cr x).mp ((tr x).mp (h i T iw it)).1).2 xb).elim
    · have eq := Z.1.eq_of_same_members B X (fun x=>⟨fun xb=>((inter x).mp xb).1,
        fun xx=>(inter x).mpr ⟨xx,fun i iw=> (ne ⟨i,iw⟩).elim⟩⟩)
      exact eq.symm ▸ ult.1.2.1

include Z in
theorem prikry_countable_tree_intersection {w F X U t A g : M.Domain}
    (hw : M.IsOmega w) (_space : Fseq_space_d J w X F)
    (ult : Maximal_d (ℳ:=M) X U) (cc : FilterZF.Cc_d w X U)
    (gf : M.IsSetFunctionFromTo J g w A)
    (trees : ∀ i C,Rd_entry_d i C g → MathiasTree Z w F X U t C) :
    ∃ V,MathiasTree Z w F X U t V ∧ ∀ i C,Rd_entry_d i C g → M.MemberSubset V C := by
  obtain ⟨o,oe,ow⟩ := hw.1.1
  obtain ⟨C0,cA,oc⟩ := gf.2.2 o ow
  have tr0 := trees o C0 oc
  obtainₛ V,vr := ⟪r ∈ F | ∀ i ∈ w,∀ C,rd_entry0_sat_l(i,C,g) → r ∈ C⟫
  have read r (rv : M.mem r V) i C (ic : Rd_entry_d i C g) :=
    ((vr r).mp rv).2 i (gf.input_mem_of_pairMember ic) C ic
  refine ⟨V,⟨tr0.1,(vr t).mpr ⟨tr0.1,fun i iw C ic=>(trees i C ic).2.1⟩,?_,?_,?_⟩,?_⟩
  · intro r rv
    exact tr0.2.2.1 r (read r rv o C0 oc)
  · intro r rv q qf qr
    exact (vr q).mpr ⟨qf,fun i iw C ic=>(trees i C ic).2.2.2.1 r (read r rv i C ic) q qf qr⟩
  · intro r rv tr
    have rf := ((vr r).mp rv).1
    obtainₛ (point) sons,sf,sr := ⟪i ∈ w ↦ B ∈ U | ∃ C,rd_entry0_sat_l(i,C,g) ∧ TreeSons(w,F,X,C,r,B)⟫ using J
    case value =>
      intro i iw
      obtain ⟨C,cA,ic⟩ := gf.2.2 i iw
      obtain ⟨B,bu,br⟩ := (trees i C ic).2.2.2.2 r (read r rv i C ic) tr
      refine ⟨B,bu,⟨C,ic,br⟩,?_⟩
      intro B' h
      obtain ⟨C',ic',br'⟩ := h
      obtain rfl := gf.1.2 _ _ _ ic ic'
      exact Z.1.eq_of_same_members B B' fun x=>(br x).trans (br' x).symm
    obtainₛ B,br := ⟪x ∈ X | ∀ i ∈ w,∀ A,rd_entry0_sat_l(i,A,sons) → x ∈ A⟫
    have bu := cc_intersection_in_filter Z ult cc sf br
    refine ⟨B,bu,fun x=>⟨?_,?_⟩⟩
    · intro xb
      obtain ⟨xx,all⟩ := (br x).mp xb
      obtain ⟨A,au,oa⟩ := sf.2.2 o ow
      obtain ⟨C,oc',law⟩ := ((sr o A).mp oa).2
      obtain ⟨_,v,vc,vf,vs⟩ := (law x).mp (all o ow A oa)
      refine ⟨xx,v,(vr v).mpr ⟨vf,?_⟩,vf,vs⟩
      intro i iw W iw'
      obtain ⟨A',a'u,ia⟩ := sf.2.2 i iw
      obtain ⟨W',iw'',law'⟩ := ((sr i A').mp ia).2
      obtain rfl := gf.1.2 _ _ _ iw' iw''
      obtain ⟨_,v',vw,v'f,vs'⟩ := (law' x).mp (all i iw A' ia)
      exact (fseq_end_rebuild_l J Z.1 vs vs').symm ▸ vw
    · rintro ⟨xx,v,vv,vf,vs⟩
      refine (br x).mpr ⟨xx,?_⟩
      intro i iw A ia
      obtain ⟨C,ic,law⟩ := ((sr i A).mp ia).2
      exact (law x).mpr ⟨xx,v,read v vv i C ic,vf,vs⟩
  · exact fun i C ic r rv=>read r rv i C ic
#print axioms prikry_countable_tree_intersection
end UltimateL.RouteCol
