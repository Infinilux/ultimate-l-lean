import ColumnPrikryNoNewReals
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- A full ground map whose omega gains no subsets gains no subsets of
any set admitting a ground injection into omega. -/
theorem no_new_counted_subsets {E : Structure.{0}} (ZE : E.Models ZF)
    (e : FullMap M E) {w P : M.Domain}
    (no : ∀ a,E.MemberSubset a (e.map w) → ∃ b,M.MemberSubset b w ∧ e.map b=a)
    (cnt : M.CardinalLessOrEqual J P w) :
    ∀ a,E.MemberSubset a (e.map P) → ∃ b,M.MemberSubset b P ∧ e.map b=a := by
  intro a asub
  obtain ⟨f,fi⟩ := cnt
  have fe := image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) e.map e.inj e.full fi
  let w' := e.map w
  let f' := e.map f
  obtainₛ A,ar := ⟪n ∈ w' | ∃ q ∈ a,rd_entry0_sat_l(q,n,f')⟫
  obtain ⟨B,Bsub,be⟩ := no A (fun n hn=>((ar n).mp hn).1)
  obtainₛ b,br := ⟪p ∈ P | ∃ n ∈ B,rd_entry0_sat_l(p,n,f)⟫
  refine ⟨b,fun q qb=>((br q).mp qb).1,?_⟩
  apply ZE.1.eq_of_same_members
  intro q
  constructor
  · intro qb
    obtain ⟨p,pb,rfl⟩ := (e.full b q).mp qb
    obtain ⟨pp,n,nb,pn⟩ := (br p).mp pb
    have ent := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 p n f).mp pn
    obtain ⟨_,v,va,vn⟩ := (ar (e.map n)).mp (be ▸ e.mem.mpr nb)
    have ve := fe.2 _ _ _ vn ent
    exact ve ▸ va
  · intro qa
    obtain ⟨p,pp,rfl⟩ := (e.full P q).mp (asub q qa)
    obtain ⟨n,nw,pn⟩ := fi.1.2.2 p pp
    have ent := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 p n f).mp pn
    have nA := (ar (e.map n)).mpr ⟨e.mem.mpr nw,e.map p,qa,ent⟩
    exact e.mem.mpr ((br p).mpr ⟨pp,n,e.mem.mp (be.symm ▸ nA),pn⟩)

#print axioms no_new_counted_subsets
end UltimateL.RouteCol
