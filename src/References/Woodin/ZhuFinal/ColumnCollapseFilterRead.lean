import ColumnCollapseRealGenerator
import YesMetaZFC.Model.Forcing.Collapse.NameCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {W E : Structure.{0}} (ZW : W.Models ZF) (ZE : E.Models ZF) (k : FullMap W E)
local_alias "K" => ZF.modelsKP ZW
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP ZE
local_alias "J" => kp_pair_l K'

/-- The actual collapse generic filter is exactly the old finite
prefixes of its genuine union function, not merely a filter that has
the same real values. -/
theorem vp_fseq_filter_read {w D P L : W.Domain} (hw : W.IsOmega w)
    (space : Fseq_space_d I w D P)
    (order : ∀p q,Rd_entry_d p q L↔W.mem p P∧W.mem q P∧W.MemberSubset q p)
    {G : W.Domain→Prop} (gen : Generic_d W P L P G) (inh : ∃x,W.mem x D)
    {g : E.Domain} (gf : E.IsSetFunctionFromTo J g (k.map w) (k.map D))
    (graph : ∀i y,Rd_entry_d i y g↔∃p,G p∧∃a c,Rd_entry_d a c p∧k.map a=i∧k.map c=y) :
    ∀p,W.mem p P→(G p↔E.MemberSubset (k.map p) g) := by
  have push p (gp : G p) : E.MemberSubset (k.map p) g := by
    obtain ⟨n,nw,pf⟩ := (space p).mp (gen.proper p gp).1
    intro s sp
    obtain ⟨t,tp,rfl⟩ := (k.full p s).mp sp
    obtain ⟨a,c,tc⟩ := pf.1.1 t tp
    have hit := (graph (k.map a) (k.map c)).mpr ⟨p,gp,a,c,⟨t,tc,tp⟩,rfl,rfl⟩
    obtain ⟨v,vc,vg⟩ := hit
    exact kpair_unique_l E ZE.1 vc (image_kpair_l k.map k.full tc) ▸ vg
  intro p pp
  refine ⟨push p,?_⟩
  intro sub
  obtain ⟨n,nw,pf⟩ := (space p).mp pp
  obtain ⟨q,gq,c,nc⟩ := fseq_generic_input_l ZW hw space order gen inh nw
  obtain ⟨m,mw,qf⟩ := (space q).mp (gen.proper q gq).1
  have nm := qf.input_mem_of_pairMember nc
  have subpq : W.MemberSubset p q := by
    intro t tp
    obtain ⟨i,a,pair⟩ := pf.1.1 t tp
    have ia : Rd_entry_d i a p := ⟨t,pair,tp⟩
    have im := ((hw.isOrdinal K).mem mw).transitive n nm i (pf.input_mem_of_pairMember ia)
    obtain ⟨c,ic⟩ := (qf.2.1 i).mp im
    have eig : Rd_entry_d (k.map i) (k.map a) g :=
      ⟨k.map t,image_kpair_l k.map k.full pair,sub _ (k.mem.mpr tp)⟩
    obtain ⟨u,up,uq⟩ := ic
    have ejg : Rd_entry_d (k.map i) (k.map c) g :=
      ⟨k.map u,image_kpair_l k.map k.full up,(push q gq) _ (k.mem.mpr uq)⟩
    have eq := k.inj (gf.1.2 _ _ _ eig ejg)
    exact kpair_unique_l W ZW.1 (eq.symm ▸ up) pair ▸ uq
  exact gen.upward q p gq pp ((order q p).mpr ⟨(gen.proper q gq).1,pp,subpq⟩)

#print axioms vp_fseq_filter_read
end UltimateL.RouteCol

