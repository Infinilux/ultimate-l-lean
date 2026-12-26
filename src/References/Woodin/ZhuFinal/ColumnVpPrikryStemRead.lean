import ColumnVpPrikryStemName
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem prikry_stem_name_read {P L b τ : M.Domain} {G : M.Domain→Prop}
    (O : Cond_order_d M P L P) (gen : Generic_d M P L P G)
    (bg : G b) (e : FullMap M (extension_l M Z P L P G))
    (checks : ∀a s,Check_d M b a s→Qval_d M P L P G s (e.map a))
    (law : PrikryStemName (M:=M) P b τ)
    {g : Name_quot_l M P L P G} (tg : Qval_d M P L P G τ g) :
    ∀z,z∈g↔∃p t C a,G p∧KPair_d M p t C∧M.mem a t∧e.map a=z := by
  intro z
  constructor
  · intro zg
    obtain ⟨s,p,⟨q,qs,qt⟩,pg,sv⟩ := (qval_mem_l O Z gen tg).mp zg
    obtain ⟨p',pp,t,C,a,s',pt,at',ck,qs'⟩ := (law q).mp qt
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qs qs'
    exact ⟨p,t,C,a,pg,pt,at',qval_unique_l (checks a s ck) sv⟩
  · rintro ⟨p,t,C,a,pg,pt,at',rfl⟩
    obtain ⟨s,ck,_,_⟩ := zf_check_l M Z (gen.proper b bg).1 a
    obtain ⟨q,qs⟩ := J.total s p
    exact (qval_mem_l O Z gen tg).mpr ⟨s,p,⟨q,qs,(law q).mpr ⟨p,(gen.proper p pg).1,t,C,a,s,pt,at',ck,qs⟩⟩,pg,checks a s ck⟩

include Z in
theorem prikry_named_branch {w F X U P L b τ : M.Domain} {G : M.Domain→Prop}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (O : Cond_order_d M P L P) (gen : Generic_d M P L P G)
    (pc : ∀ p,M.mem p P↔MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (bg : G b) (e : FullMap M (extension_l M Z P L P G))
    (checks : ∀a s,Check_d M b a s→Qval_d M P L P G s (e.map a))
    (law : PrikryStemName (M:=M) P b τ)
    {g : Name_quot_l M P L P G} (tg : Qval_d M P L P G τ g) :
    let N := extension_l M Z P L P G
    let W := preserves_zf_l O Z gen
    N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) g (e.map w) (e.map X)∧
    ∀p t C,KPair_d M p t C→MathiasTree Z w F X U t C→
       (G p↔TreeFits (M:=N) (e.map F) g (e.map t) (e.map C)) := by
  let N := extension_l M Z P L P G
  let W := preserves_zf_l O Z gen
  obtain ⟨H,hr,_⟩ := gen.value_set_l Z O e.map (fun a=>by
    obtain ⟨s,ck,_,_⟩ := zf_check_l M Z (gen.proper b bg).1 a
    exact ⟨b,s,bg,ck,checks a s ck⟩)
  have gr p : G p↔N.mem (e.map p) H := by
    exact ⟨fun h=>(hr (e.map p)).mpr ⟨p,h,rfl⟩,fun h=>by
      obtain ⟨q,gq,eq⟩ := (hr (e.map p)).mp h
      exact e.inj eq ▸ gq⟩
  have hh : N.MemberSubset H (e.map P) := by
    intro x xh
    obtain ⟨p,pg,rfl⟩ := (hr x).mp xh
    exact e.mem.mpr (gen.proper p pg).1
  have ge : Generic_d M P L P (fun p=>N.mem (e.map p) H) := by
    have eq : (fun p=>N.mem (e.map p) H)=G := funext fun p=>propext (gr p).symm
    rw [eq]; exact gen
  obtain ⟨o,oe,_⟩ := hw.1.1
  have empty : ∀ a,¬N.mem a (e.map o) := by
    intro a ha
    obtain ⟨z,zo,_⟩ := (e.full o a).mp ha
    exact oe z zo
  have trivial p t C (_ : N.mem (e.map p) H) (_ : KPair_d M p t C) :
      BitFit (M:=N) (e.map o) (e.map o) (e.map o) (e.map t) := by
    rintro i x ix
    exact iff_of_false (empty x) (fun ⟨q,_,qo⟩=>empty q qo)
  obtain ⟨h,hf,_,fits⟩ := mathias_generic_branch W Z e hw space ult pc order O hh ge trivial
  have read := prikry_stem_name_read Z O gen bg e checks law tg
  have same : g=h := W.1.eq_of_same_members _ _ fun z=>by
    constructor
    · intro zg
      obtain ⟨p,t,C,a,pg,pt,at',rfl⟩ := (read z).mp zg
      obtain ⟨s,V,ps,st⟩ := (pc p).mp (gen.proper p pg).1
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pt ps
      exact ((fits p t C pt st).mp ((gr p).mp pg)).1 (e.map a) (e.mem.mpr at')
    · intro zh
      obtain ⟨i,x,ix⟩ := hf.1.1 z zh
      have ih : Rd_entry_d i x h := ⟨z,ix,zh⟩
      obtain ⟨i',iw,rfl⟩ := (e.full w i).mp (hf.input_mem_of_pairMember ih)
      obtain ⟨D,dense,dr⟩ := mathias_digit_dense Z hw space ult pc order O iw
      obtain ⟨p,pg,pd⟩ := gen.meets b bg D (fun r rr=>dense.2 r rr.1 rr.2.1)
      obtain ⟨pp,t,C,pt,x',i'x⟩ := (dr p).mp pd
      obtain ⟨t',C',pt',st⟩ := (pc p).mp pp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pt pt'
      obtain ⟨a,ai,at'⟩ := i'x
      have ag : N.mem (e.map a) g := (read (e.map a)).mpr ⟨p,t,C,a,pg,pt,at',rfl⟩
      have ah := ((fits p t C pt st).mp ((gr p).mp pg)).1 (e.map a) (e.mem.mpr at')
      have ai' := image_kpair_l e.map e.full ai
      have eqx := hf.1.2 (e.map i') x (e.map x') ih ⟨e.map a,ai',ah⟩
      have eq := kpair_unique_l N W.1 ix (eqx.symm ▸ ai')
      exact eq.symm ▸ ag
  refine ⟨same.symm ▸ hf,?_⟩
  intro p t C pt ct
  exact (gr p).trans (same.symm ▸ fits p t C pt ct)

#print axioms prikry_named_branch
end UltimateL.RouteCol
