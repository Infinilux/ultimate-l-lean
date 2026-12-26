import UltimateL_WoodinHomStarCatalog

/-! # Exact transport of a bounded answer graph

The comparison hypothesis is about the fixed query on individual
matched reals. It neither assumes the answer sets are matched nor
that the two relative models compute the same powerset of the reals.
The same bounded parameter, ordinal code, and actual answer are
identified by extensionality. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v t
variable {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{t}}
variable (Z : M.Models ZF) (ZN : N.Models ZF) (ZD : D.Models ZF) (e : FullMap M D) (f : FullMap N D)

include ZD in
/-- Pointwise equality of the single intended query on the matched
real set is enough to match two internally computed answer sets,
without presupposing that either powerset transfers. -/
theorem output_answer_images_eq {R Γ b q A : M.Domain} {R' Γ' b' q' A' : N.Domain}
    (re : e.map R = f.map R')
    (out : Output Z R Γ b q A) (out' : Output ZN R' Γ' b' q' A')
    (same : ∀ x y, M.mem x R → N.mem y R' → e.map x = f.map y →
      (Query Z Γ b q x ↔ Query ZN Γ' b' q' y)) : e.map A = f.map A' := by
  apply ZD.1.eq_of_same_members
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := (e.full A z).mp hz
    obtain ⟨xr,val⟩ := (out x).mp hx
    obtain ⟨y,yr,eq⟩ := (f.full R' (e.map x)).mp (re ▸ e.mem.mpr xr)
    exact (f.full A' _).mpr ⟨y,(out' y).mpr ⟨yr,(same x y xr yr eq.symm).mp val⟩,eq⟩
  · intro hz
    obtain ⟨y,hy,rfl⟩ := (f.full A' z).mp hz
    obtain ⟨yr,val⟩ := (out' y).mp hy
    obtain ⟨x,xr,eq⟩ := (e.full R (f.map y)).mp (re.symm ▸ f.mem.mpr yr)
    exact (e.full A _).mpr ⟨x,(out x).mpr ⟨xr,(same x y xr yr eq).mpr val⟩,eq⟩

section Tables
variable {R Γ β Q F P : M.Domain} {R' Γ' β' Q' F' P' : N.Domain}
variable (re : e.map R = f.map R') (ge : e.map Γ = f.map Γ') (oe : e.map β = f.map β')
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
variable (prod : M.IsCartesianProduct I Q Γ β) (prod' : N.IsCartesianProduct J Q' Γ' β')
variable (fn : M.IsSetFunctionFromTo I F Q P) (fn' : N.IsSetFunctionFromTo J F' Q' P')
variable (rd : ∀ b q t A, M.mem b Γ → M.mem q β → KPair_d M t b q →
  (Rd_entry_d t A F ↔ Output Z R Γ b q A))
variable (rd' : ∀ b q t A, N.mem b Γ' → N.mem q β' → KPair_d N t b q →
  (Rd_entry_d t A F' ↔ Output ZN R' Γ' b q A))
variable (same : ∀ b b' q q', M.mem b Γ → N.mem b' Γ' → M.mem q β → N.mem q' β' →
  e.map b = f.map b' → e.map q = f.map q' →
  ∀ x y, M.mem x R → N.mem y R' → e.map x = f.map y →
    (Query Z Γ b q x ↔ Query ZN Γ' b' q' y))

include Z ZN ZD re ge oe prod fn rd rd' same in
private theorem output_graph_image_subset : D.MemberSubset (e.map F) (f.map F') := by
  intro v hv
  obtain ⟨u,uf,rfl⟩ := (e.full F v).mp hv
  obtain ⟨t,A,pt⟩ := fn.1.1 u uf
  have row : Rd_entry_d t A F := ⟨u,pt,uf⟩
  obtain ⟨b,bg,q,qβ,tq⟩ := (prod t).mp (fn.input_mem_of_pairMember row)
  obtain ⟨b',bg',eb⟩ := (f.full Γ' (e.map b)).mp (ge ▸ e.mem.mpr bg)
  obtain ⟨q',qβ',eq⟩ := (f.full β' (e.map q)).mp (oe ▸ e.mem.mpr qβ)
  have a := (rd b q t A bg qβ tq).mp row
  obtain ⟨A',a'⟩ := output_exists ZN R' Γ' b' q'
  have ea := output_answer_images_eq Z ZN ZD e f re a a'
    (same b b' q q' bg bg' qβ qβ' eb.symm eq.symm)
  obtain ⟨t',tq'⟩ := J.total b' q'
  obtain ⟨u',pu',u'f⟩ := (rd' b' q' t' A' bg' qβ' tq').mpr a'
  have moved : KPair_d D (f.map t') (e.map b) (e.map q) :=
    eb ▸ eq ▸ image_kpair_l f.map f.full tq'
  have et := kpair_unique_l D ZD.1 (image_kpair_l e.map e.full tq) moved
  have moved' : KPair_d D (f.map u') (e.map t) (e.map A) :=
    et.symm ▸ ea.symm ▸ image_kpair_l f.map f.full pu'
  have eu := kpair_unique_l D ZD.1 (image_kpair_l e.map e.full pt) moved'
  exact (f.full F' _).mpr ⟨u',u'f,eu.symm⟩

include Z ZN ZD re ge oe prod prod' fn fn' rd rd' same in
/-- Exact shared bounded graph. Matching a pointclass parameter and
an ordinal code still requires pointwise query agreement; matching
only the three container sets does not by itself imply the latter. -/
theorem output_graph_images_eq : e.map F = f.map F' := by
  apply ZD.1.eq_of_same_members
  intro v
  refine ⟨output_graph_image_subset Z ZN ZD e f re ge oe prod fn rd rd' same v,?_⟩
  refine output_graph_image_subset ZN Z ZD f e re.symm ge.symm oe.symm prod' fn' rd' rd
    (fun b' b q' q bg' bg qβ' qβ eb eq y x yr xr ex =>
      (same b b' q q' bg bg' qβ qβ' eb.symm eq.symm x y xr yr ex.symm).symm) v

end Tables
#print axioms output_answer_images_eq
#print axioms output_graph_images_eq
end UltimateL.Intro.WeakCollapse
