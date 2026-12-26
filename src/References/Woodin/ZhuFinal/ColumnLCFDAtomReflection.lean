import ColumnLCFDAtomPacket
import ColumnLCFDFixedReflection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem atom_reflection_exists (tests:List Lr_formula) (D:M.Domain)
    {w R θ Ar J:M.Domain} (real:Baire_d I w R)
    (hart:M.IsHartogsNumber I θ R) (reg:M.IsRegularCardinal I θ)
    (lim:∀a,M.mem a θ→∃b,M.mem b θ∧M.mem a b):
    ∃(P:M.Domain) (T:FixedReflection C packed_atom_schema P θ R w Ar J),
      ∀ (φ:Formula 1 4) (cl:φ.FreeClosed), (⟨4,φ,cl⟩:Lr_formula)∈tests→∀y,M.mem y R→
        ∃r,M.mem r R∧∀H c,M.mem H T.X→M.mem c θ→
          (packed_atom_schema.denote (⟨fun i=>[H,c,P].get i,fun _=>P⟩:Env M 3) r↔
           Formula.satisfies (⟨fun i=>[y,H,c,D].get i,fun _=>D⟩:Env M 4) φ):=by
  obtain ⟨P0,space⟩:=record_space C θ R
  obtain ⟨Hist,hs⟩:=history_space Z θ P0 hart.1
  obtain ⟨a,ar⟩:=KP.exists_pair K R Hist
  obtain ⟨b,br⟩:=KP.exists_pair K θ D
  obtain ⟨L,lr⟩:=KP.exists_unionOfTwo K a b
  have rL: M.mem R L:=(lr R).mpr (.inl ((ar R).mpr (.inl rfl)))
  have hL: M.mem Hist L:=(lr Hist).mpr (.inl ((ar Hist).mpr (.inr rfl)))
  have θL: M.mem θ L:=(lr θ).mpr (.inr ((br θ).mpr (.inl rfl)))
  have dL: M.mem D L:=(lr D).mpr (.inr ((br D).mpr (.inr rfl)))
  obtain ⟨f,ref⟩:=atom_frame_exists Z tests real rL hL θL dL
  obtain ⟨P,pack⟩:=atom_packet_exists Z w R f.Y f.model f.C f.N f.z f.o f.t f.u D
  obtain ⟨T⟩:=fixed_reflection_exists C packed_atom_schema P (w:=w) (Ar:=Ar) (J:=J) hart reg lim
  have pe:P0=T.P:=Z.1.eq_of_same_members _ _ fun t=>(space t).trans (T.recordSpace t).symm
  have xe:Hist=T.X:=Z.1.eq_of_same_members _ _ fun H=>(hs H).trans (pe.symm ▸ (T.hspace H).symm)
  refine ⟨P,T,?_⟩
  intro φ cl test y yr
  obtain ⟨r,rr,read⟩:=atom_frame_fixed_query Z f yr φ cl (ref ⟨4,φ,cl⟩ test)
  exact ⟨r,rr,fun H c hh ct=>(packed_atom_read Z pack H c r).trans (read H c (xe.symm ▸ hh) ct)⟩

theorem atom_actual_reflection (tests:List Lr_formula) (D:M.Domain)
    {w R θ Ar J:M.Domain} (real:Baire_d I w R)
    (prod:M.IsCartesianProduct I Ar w w) (inj:M.IsSetInjectionFromTo I J Ar w)
    (hart:M.IsHartogsNumber I θ R) (reg:M.IsRegularCardinal I θ)
    (lim:∀a,M.mem a θ→∃b,M.mem b θ∧M.mem a b):
    ∃(P:M.Domain) (T:FixedReflection C packed_atom_schema P θ R w Ar J),
      ∀ (φ:Formula 1 4) (cl:φ.FreeClosed),(⟨4,φ,cl⟩:Lr_formula)∈tests→
        ∀y,M.mem y R→∀c,M.mem c θ→
        Formula.satisfies (⟨fun i=>[y,T.H,c,D].get i,fun _=>D⟩:Env M 4) φ→
        ∃i,M.mem i T.len∧∃s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
          Formula.satisfies (⟨fun j=>[y,s.pre,s.c,D].get j,fun _=>D⟩:Env M 4) φ:=by
  obtain ⟨P,T,deck⟩:=atom_reflection_exists C tests D real (Ar:=Ar) (J:=J) hart reg lim
  refine ⟨P,T,?_⟩
  intro φ cl test y yr c ct truth
  obtain ⟨r,rr,read⟩:=deck φ cl test y yr
  have hy:M.mem T.H T.X:=(T.hspace T.H).mpr ⟨T.len,T.lt,T.hf⟩
  obtain ⟨i,ii,s,h⟩:=fixed_semantic_reflection C T real prod inj ct rr ((read T.H c hy ct).mpr truth)
  exact ⟨i,ii,s,(read s.pre s.c (fixed_prefix_in C T ii s) s.cθ).mp h⟩

#print axioms atom_reflection_exists
#print axioms atom_actual_reflection
end UltimateL.RouteCol.LCFD
