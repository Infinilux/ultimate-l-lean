import ColumnInaccessible
import ColumnSubsetsCountable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M V U W : Structure.{0}} (Z : M.Models ZF) (S : V.Models ZF) (A : U.Models ZF) (T : W.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP S)
local_alias "H" => kp_pair_l (ZF.modelsKP A)
local_alias "L" => kp_pair_l (ZF.modelsKP T)

include Z A T in
theorem power_column_cover_via_real_codes (e : FullMap V M) (j : FullMap U M) (h : FullMap W M)
    {α P : V.Domain} {w R p f : U.Domain} {v a g D G : W.Domain}
    (real : Baire_d H w R) (hv : W.IsOmega v)
    (eqp : j.map p=e.map α) (eqa : h.map a=e.map α)
    (eqw : j.map w=h.map v) (eqf : j.map f=h.map g)
    (fn : U.IsSetFunctionFromTo H f w p) (fo : U.IsSetSurjectiveOnto H f w p)
    (gf : W.IsSetFunctionFromTo L G v D) (go : W.IsSetSurjectiveOnto L G v D)
    (coverReal : ∀ c,U.mem c R → M.mem (j.map c) (h.map D))
    (lift : ∀ x,V.mem x P → ∃ y : U.Domain,j.map y=e.map x)
    (powers : ∀ x,V.mem x P → V.MemberSubset x α) :
    ∃ C : W.Domain,W.CardinalLessOrEqual L C v ∧ ∀ x,V.mem x P → M.mem (e.map x) (h.map C) := by
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  obtain ⟨s,ss,sw⟩ := real.1.1.2 o ow
  have ne : s≠o := fun eq=>oe o (eq ▸ ss.predecessor_mem)
  obtain ⟨s',_vs,es⟩ := (h.full v (j.map s)).mp (eqw ▸ j.mem.mpr sw)
  obtainₛ C,cr,F,ff,fr := ⟪d ∈ D ↦ x | ∀ z, z ∈ x ↔ z ∈ a ∧
    ∃ i ∈ v,rd_entry0_sat_l(i,z,g) ∧ rd_entry0_sat_l(i,s',d)⟫ using L
  case total =>
    intro d dd
    obtainₛ X,read := ⟪z ∈ a | ∃ i ∈ v,rd_entry0_sat_l(i,z,g) ∧ rd_entry0_sat_l(i,s',d)⟫
    exact ⟨X,read⟩
  case unique =>
    intro d dd x y hx hy
    exact T.1.eq_of_same_members x y (fun z=>(hx z).trans (hy z).symm)
  obtain ⟨F',fn',fr'⟩ := ZF.fseq_compose_l L T ff gf
  have onto : W.IsSetSurjectiveOnto L F' v C := by
    intro x xc
    obtain ⟨d,dD,read⟩ := (cr x).mp xc
    obtain ⟨i,iv,id⟩ := go d dD
    exact ⟨i,iv,(fr'.2 i x).mpr ⟨d,id,(fr d x).mpr ⟨dD,read⟩⟩⟩
  obtain ⟨k,kj,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal T L (hv.isOrdinal (ZF.modelsKP T)) fn' onto
  refine ⟨C,⟨k,kj⟩,?_⟩
  intro x xP
  obtain ⟨y,ey⟩ := lift x xP
  obtain ⟨c,cR,code⟩ := subset_code_exists A (A:=y) real fn ow sw
  obtain ⟨d,dD,ed⟩ := (h.full D (j.map c)).mp (coverReal c cR)
  obtain ⟨X,XC,dX⟩ := ff.2.2 d dD
  have read := ((fr d X).mp dX).2
  have sub : M.MemberSubset (e.map x) (e.map α) := by
    intro t tx
    obtain ⟨b,bx,rfl⟩ := (e.full x t).mp tx
    exact e.mem.mpr (powers x xP b bx)
  have ps (z : U.Domain) (zp : U.mem z p) (i : U.Domain) (iw : U.mem i w) (iz : Rd_entry_d i z f) :
      U.mem z y ↔ Rd_entry_d i s c := by
    constructor
    · intro zy; exact (code i iw s sw).mpr ⟨z,zp,iz,.inl ⟨zy,rfl⟩⟩
    · intro is
      obtain ⟨z',_,iz',hit⟩ := (code i iw s sw).mp is
      obtain rfl := fn.1.2 i z z' iz iz'
      exact hit.elim (fun b=>b.1) (fun b=>(ne b.2).elim)
  have entU (i z F : U.Domain) :
      Rd_entry_d i z F ↔ Rd_entry_d (j.map i) (j.map z) (j.map F) :=
    image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP A)) Z.1 i z F
  have entW (i z F : W.Domain) :
      Rd_entry_d i z F ↔ Rd_entry_d (h.map i) (h.map z) (h.map F) :=
    image_entry_iff_l h.map h.inj h.full (KP.exists_pair (ZF.modelsKP T)) Z.1 i z F
  have eqX : h.map X=e.map x := by
    apply Z.1.eq_of_same_members _ _
    intro z
    constructor
    · intro zX
      obtain ⟨b,bX,rfl⟩ := (h.full X z).mp zX
      obtain ⟨ba,i,iv,ib,is⟩ := (read b).mp bX
      obtain ⟨t,tp,et⟩ := (j.full p (h.map b)).mp (eqp.symm ▸ eqa ▸ h.mem.mpr ba)
      obtain ⟨n,nw,en⟩ := (j.full w (h.map i)).mp (eqw.symm ▸ h.mem.mpr iv)
      have ib' := (entU n t f).mpr (by rw [en,et,eqf]; exact (entW i b g).mp ib)
      have is' := (entU n s c).mpr (by rw [en,←es,←ed]; exact (entW i s' d).mp is)
      exact ey ▸ et ▸ j.mem.mpr ((ps t tp n nw ib').mpr is')
    · intro zx
      obtain ⟨b,ba,rfl⟩ := (h.full a z).mp (eqa.symm ▸ sub z zx)
      obtain ⟨t,tp,et⟩ := (j.full p (h.map b)).mp (eqp.symm ▸ eqa ▸ h.mem.mpr ba)
      obtain ⟨n,nw,nt⟩ := fo t tp
      obtain ⟨i,iv,ei⟩ := (h.full v (j.map n)).mp (eqw ▸ j.mem.mpr nw)
      have ty := j.mem.mp (ey.symm ▸ et.symm ▸ zx)
      have ib := (entW i b g).mpr (by rw [ei,←et,←eqf]; exact (entU n t f).mp nt)
      have is := (entW i s' d).mpr (by rw [ei,es,ed]; exact (entU n s c).mp ((ps t tp n nw nt).mp ty))
      exact h.mem.mpr ((read b).mpr ⟨ba,i,iv,ib,is⟩)
  exact eqX ▸ h.mem.mpr XC

#print axioms power_column_cover_via_real_codes
end UltimateL.RouteCol
