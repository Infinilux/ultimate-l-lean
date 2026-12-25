import UltimateL_Woodin44RankSimulation
import UltimateL_Woodin44NativeClassQuotient

/-! A precise reduction of the ②-2 return problem. When actual
source child edges can be read on the surjective real names in the
original model, the true section height comparisons are already
there. Duplicate names do not change ranks, and the rank graph of
the ordinal tree itself need not belong to the original model. -/
namespace UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {D N : Structure.{0}} (Z : D.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "L" => ZF.modelsKP W
local_alias "I" => kp_pair_l L

include Z in
theorem wf_of_true_rank {X R F : D.Domain} (wr : Wr_d J X R F) : Wf_rel_d X R := by
  intro A sub ne
  obtain ⟨x,xA⟩ := ne
  obtain ⟨a,xa⟩ := (wr.2.1 x).mp (sub x xA)
  obtainₛ U,u := ⟪a ∪ {a}⟫
  obtainₛ V,v := ⟪i ∈ U | ∃ x ∈ A, rd_entry0_sat_l(x,i,F)⟫
  obtain ⟨i,iV,least⟩ := KP.mem_minimal_exists_d K ⟨a,(v a).mpr ⟨(u a).mpr (.inr rfl),x,xA,xa⟩⟩
  obtain ⟨iU,p,pA,pi⟩ := (v i).mp iV
  refine ⟨p,pA,fun q qA qp => ?_⟩
  obtain ⟨j,qj⟩ := (wr.2.1 q).mp (sub q qA)
  have ji := ((wr.2.2 p i pi).2 j).mpr ⟨q,j,sub q qA,qp,qj,.inl rfl⟩
  exact least j ((v j).mpr ⟨(u j).mpr (.inl (((u i).mp iU).elim
    (fun ia => (wr.2.2 x a xa).1.transitive i ia j ji) (fun eq => eq ▸ ji))),q,qA,qj⟩) ji

include Z in
/-- Duplicating a vertex by any nonempty fiber preserves true ranks,
provided each actual child edge is pulled back exactly. The function
to vertices is surjective, not injective. -/
theorem true_rank_on_names {A C R S F h : D.Domain}
    (wr : Wr_d J C R F) (fn : D.IsSetFunctionFromTo J h A C)
    (onto : D.IsSetSurjectiveOnto J h A C)
    (edge : ∀ a b c d, Rd_entry_d a c h → Rd_entry_d b d h →
      (Rd_entry_d a b S ↔ Rd_entry_d c d R)) :
    ∃ η G, D.IsSetFunctionFromTo J G A η ∧ Wr_d J A S G ∧
      ∀ a v, Rd_entry_d a v G ↔ ∃ c, Rd_entry_d a c h ∧ Rd_entry_d c v F := by
  obtainₛ (via []) η,range := ⟪a ∈ A ↦ v | ∃ c ∈ C, rd_entry0_sat_l(a,c,h) ∧ rd_entry0_sat_l(c,v,F)⟫ using J
  case total =>
    intro a aa
    obtain ⟨c,cC,ac⟩ := fn.2.2 a aa
    obtain ⟨v,cv⟩ := (wr.2.1 c).mp cC
    exact ⟨v,c,cC,ac,cv⟩
  case unique =>
    intro a aa v v' hv hv'
    obtain ⟨c,_,ac,cv⟩ := hv
    obtain ⟨c',_,ac',cv'⟩ := hv'
    obtain rfl := fn.1.2 a c c' ac ac'
    exact wr.1.2 c v v' cv cv'
  obtainₛ (point) G,gfn,read := ⟪a ∈ A ↦ v ∈ η |
    ∃ c ∈ C, rd_entry0_sat_l(a,c,h) ∧ rd_entry0_sat_l(c,v,F)⟫ using J
  case value =>
    intro a aa
    obtain ⟨c,cC,ac⟩ := fn.2.2 a aa
    obtain ⟨v,cv⟩ := (wr.2.1 c).mp cC
    refine ⟨v,(range v).mpr ⟨a,aa,c,cC,ac,cv⟩,⟨c,cC,ac,cv⟩,?_⟩
    rintro v' ⟨c',_,ac',cv'⟩
    obtain rfl := fn.1.2 a c c' ac ac'
    exact wr.1.2 c v v' cv cv'
  have law a v : Rd_entry_d a v G ↔ ∃ c, Rd_entry_d a c h ∧ Rd_entry_d c v F := by
    exact (read a v).trans ⟨fun ⟨_,c,_,ac,cv⟩ => ⟨c,ac,cv⟩,
      fun ⟨c,ac,cv⟩ => ⟨fn.input_mem_of_pairMember ac,c,fn.output_mem_of_pairMember ac,ac,cv⟩⟩
  refine ⟨η,G,gfn,⟨gfn.1,gfn.2.1,?_⟩,law⟩
  intro a v av
  obtain ⟨c,ac,cv⟩ := (law a v).mp av
  refine ⟨(wr.2.2 c v cv).1,fun i => ?_⟩
  rw [(wr.2.2 c v cv).2 i]
  constructor
  · rintro ⟨d,j,dC,dc,dj,ij⟩
    obtain ⟨b,bA,bd⟩ := onto d dC
    exact ⟨b,j,bA,(edge b a d c bd ac).mpr dc,(law b j).mpr ⟨d,bd,dj⟩,ij⟩
  · rintro ⟨b,j,bA,ba,bj,ij⟩
    obtain ⟨d,bd,dj⟩ := (law b j).mp bj
    exact ⟨d,j,fn.output_mem_of_pairMember bd,(edge b a d c bd ac).mp ba,dj,ij⟩

include Z W in
theorem wf_of_full_image (e : FullMap N D) {A R : N.Domain}
    (wf : Wf_rel_d (e.map A) (e.map R)) : Wf_rel_d A R := by
  intro B sub ne
  obtain ⟨a,ab⟩ := ne
  have upsub := (image_subset_iff_l e.map e.inj e.full).mpr sub
  obtain ⟨p,pB,least⟩ := wf (e.map B) upsub ⟨e.map a,e.mem.mpr ab⟩
  obtain ⟨p',pb,rfl⟩ := (e.full B p).mp pB
  refine ⟨p',pb,fun q qb qp => ?_⟩
  exact least (e.map q) (e.mem.mpr qb)
    ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair L) Z.1 q p' R).mp qp)

include Z W in
/-- Native Wr height functions are absolute upward for full maps,
because the image has exactly the same members at each ordinal and
at each vertex. No assumed outer wellfoundedness is required for
this transfer. -/
theorem true_rank_image (e : FullMap N D) {A R F η : N.Domain}
    (fn : N.IsSetFunctionFromTo I F A η) (wr : Wr_d I A R F) :
    Wr_d J (e.map A) (e.map R) (e.map F) := by
  let up := KP.kp_function_from_to_image_l L K e.map e.inj e.full fn
  let rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair L) Z.1
  refine ⟨up.1,up.2.1,?_⟩
  intro a v av
  obtain ⟨x,xA,rfl⟩ := (e.full A a).mp (up.input_mem_of_pairMember av)
  obtain ⟨j,jη,rfl⟩ := (e.full η v).mp (up.output_mem_of_pairMember av)
  have xj := (rd x j F).mpr av
  refine ⟨(image_ordinal_kp_iff_l e.map e.inj e.full L K).mp (wr.2.2 x j xj).1,fun i => ?_⟩
  constructor
  · intro ij
    obtain ⟨i',ij',rfl⟩ := (e.full j i).mp ij
    obtain ⟨y,k,yA,yx,yk,ik⟩ := ((wr.2.2 x j xj).2 i').mp ij'
    exact ⟨e.map y,e.map k,e.mem.mpr yA,(rd y x R).mp yx,(rd y k F).mp yk,
      ik.imp (congrArg e.map) e.mem.mpr⟩
  · rintro ⟨b,k,bA,bx,bk,ik⟩
    obtain ⟨y,yA,rfl⟩ := (e.full A b).mp bA
    obtain ⟨l,lη,rfl⟩ := (e.full η k).mp (up.output_mem_of_pairMember bk)
    have yx := (rd y x R).mpr bx
    have yl := (rd y l F).mpr bk
    rcases ik with rfl|il
    · exact e.mem.mpr (((wr.2.2 x j xj).2 l).mpr ⟨y,l,yA,yx,yl,.inl rfl⟩)
    · obtain ⟨t,tl,rfl⟩ := (e.full l i).mp il
      exact e.mem.mpr (((wr.2.2 x j xj).2 t).mpr ⟨y,l,yA,yx,yl,.inr tl⟩)

include Z W in
/-- The real-named child relation is the sufficient native object, not
the original comparison. From it we construct the original model's
true ordinal-rank comparison for the actual outer section. -/
theorem named_rank_comparison_return (e : FullMap N D) {A R : N.Domain}
    {C S F h : D.Domain} (wr : Wr_d J C S F)
    (fn : D.IsSetFunctionFromTo J h (e.map A) C)
    (onto : D.IsSetSurjectiveOnto J h (e.map A) C)
    (edges : ∀ a b : N.Domain, ∀ c d, Rd_entry_d (e.map a) c h → Rd_entry_d (e.map b) d h →
      (Rd_entry_d a b R ↔ Rd_entry_d c d S)) :
    ∃ η G O : N.Domain, N.IsOrdinal η ∧ N.IsSetFunctionFromTo I G A η ∧ Wr_d I A R G ∧
      ∀ a b : N.Domain, ∀ c d α β,
        Rd_entry_d (e.map a) c h → Rd_entry_d (e.map b) d h →
        Rd_entry_d c α F → Rd_entry_d d β F →
        (Rd_entry_d a b O ↔ α=β ∨ D.mem α β) := by
  let rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair L) Z.1
  have upedge a b c d (ac : Rd_entry_d a c h) (bd : Rd_entry_d b d h) :
      Rd_entry_d a b (e.map R) ↔ Rd_entry_d c d S := by
    obtain ⟨a',aA,rfl⟩ := (e.full A a).mp (fn.input_mem_of_pairMember ac)
    obtain ⟨b',bA,rfl⟩ := (e.full A b).mp (fn.input_mem_of_pairMember bd)
    exact (rd a' b' R).symm.trans (edges a' b' c d ac bd)
  obtain ⟨η',G',gg,gr,law⟩ := true_rank_on_names Z wr fn onto upedge
  have wf := wf_of_true_rank Z gr
  obtain ⟨η,G,oo,gf,ontoG,gord⟩ := wr_exists_l I W (wf_of_full_image Z W e wf)
  have upWr := true_rank_image Z W e gf gord
  have same := wr_unique_l J Z wf upWr gr
  obtainₛ O,_rel,read := ⟪a,b ∈ A | ∃ i ∈ η, ∃ j ∈ η,
    rd_entry0_sat_l(a,i,G) ∧ rd_entry0_sat_l(b,j,G) ∧ ((∀ k,k ∈ i ↔ k ∈ j) ∨ i ∈ j)⟫ using I
  refine ⟨η,G,O,oo,gf,gord,?_⟩
  intro a b c d α β ac bd cα dβ
  have av : Rd_entry_d (e.map a) α (e.map G) := same ▸ (law _ _).mpr ⟨c,ac,cα⟩
  have bv : Rd_entry_d (e.map b) β (e.map G) := same ▸ (law _ _).mpr ⟨d,bd,dβ⟩
  have fn' := KP.kp_function_from_to_image_l L K e.map e.inj e.full gf
  obtain ⟨i,iη,rfl⟩ := (e.full η α).mp (fn'.output_mem_of_pairMember av)
  obtain ⟨j,jη,rfl⟩ := (e.full η β).mp (fn'.output_mem_of_pairMember bv)
  have ai := (rd a i G).mpr av
  have bj := (rd b j G).mpr bv
  constructor
  · intro ab
    obtain ⟨_,_,k,_,l,_,ak,bl,kl⟩ := (read a b).mp ab
    obtain rfl := gf.1.2 _ _ _ ai ak
    obtain rfl := gf.1.2 _ _ _ bj bl
    exact kl.imp (fun h => congrArg e.map (W.1.eq_of_same_members _ _ h)) e.mem.mpr
  · intro ab
    exact (read a b).mpr ⟨gf.input_mem_of_pairMember ai,gf.input_mem_of_pairMember bj,
      i,iη,j,jη,ai,bj,ab.imp (fun (eq : e.map i=e.map j) => by obtain rfl := e.inj eq; exact fun _ => Iff.rfl) e.mem.mp⟩

#print axioms true_rank_on_names
#print axioms true_rank_image
#print axioms named_rank_comparison_return
end UltimateL.Woodin44.SectionProfiles
