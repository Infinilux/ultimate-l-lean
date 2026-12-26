import ColumnBoundFactorRank
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE

def GroundEqOn {M : Structure.{0}} (f g p : M.Domain) : Prop :=
  ∀ x,M.mem x p → ∃ y,Rd_entry_d x y f ∧ Rd_entry_d x y g
def GroundMemOn {M : Structure.{0}} (f g p : M.Domain) : Prop :=
  ∀ x,M.mem x p → ∃ y z,Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ M.mem y z

structure PositiveFactorQuotient (e : FullMap M E) (X H P C T : E.Domain) : Prop where
  proj : E.IsSetFunctionFromTo JE P X C
  onto : E.IsSetSurjectiveOnto JE P X C
  eq_read : ∀ f g a b,Rd_entry_d (e.map f) a P → Rd_entry_d (e.map g) b P →
    (a=b ↔ ∃ p,E.mem (e.map p) H ∧ GroundEqOn f g p)
  mem_read : ∀ f g a b,Rd_entry_d (e.map f) a P → Rd_entry_d (e.map g) b P →
    (Rd_entry_d a b T ↔ ∃ p,E.mem (e.map p) H ∧ GroundMemOn f g p)

include Z ZE in
theorem positive_factor_quotient (e : FullMap M E) {w R S V X P L : M.Domain} {H : E.Domain}
    (real : Baire_d J w R) (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (hsub : E.MemberSubset H (e.map P))
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (all : ∀ f,M.mem f X → Fn0_d R V f) (ne : ∃ f,M.mem f X) :
    ∃ Q C T,PositiveFactorQuotient ZE e (e.map X) H Q C T := by
  obtain ⟨U,filter,proper,ur,dec⟩ := positive_generic_filter Z ZE real e pc order hsub gen
  let R' := e.map R
  let V' := e.map V
  let X' := e.map X
  obtainₛ T₀,_tr,tr := ⟪a,b ∈ V' | a ∈ b⟫ using JE
  have funs f (fx : E.mem f X') : Fn0_d R' V' f := by
    obtain ⟨g,gx,rfl⟩ := (e.full X f).mp fx
    exact (rq_fn_image_l Z ZE e.map e.inj e.full R V g).mp (all g gx)
  obtain ⟨f,fx⟩ := ne
  obtain ⟨c,Q,C,T,rp⟩ := rp_model_exists_l JE ZE filter.base_l funs ⟨e.map f,e.mem.mpr fx⟩ T₀
  have sub {p} (ph : E.mem (e.map p) H) : M.MemberSubset p R :=
    ((pc p).mp (gen.proper p ph).1).1
  have sent {p : M.Domain} (ph : E.mem (e.map p) H) : E.mem (e.map p) U :=
    (ur _).mpr ⟨(image_subset_iff_l e.map e.inj e.full).mpr (sub ph),e.map p,ph,fun _ h=>h⟩
  have pick {A : E.Domain} (au : E.mem A U) : ∃ p,E.mem (e.map p) H ∧ E.MemberSubset (e.map p) A := by
    obtain ⟨_,p,ph,pa⟩ := (ur A).mp au
    obtain ⟨q,qP,rfl⟩ := (e.full P p).mp (hsub p ph)
    exact ⟨q,ph,pa⟩
  have ent (x y f : M.Domain) : Rd_entry_d x y f ↔ Rd_entry_d (e.map x) (e.map y) (e.map f) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 x y f
  have out {f : M.Domain} (x : M.Domain) (r : E.Domain)
      (xr : Rd_entry_d (e.map x) r (e.map f)) : ∃ y,Rd_entry_d x y f ∧ e.map y=r := by
    obtain ⟨p,pp,pf⟩ := xr
    obtain ⟨q,qf,eq⟩ := (e.full f p).mp pf
    obtain ⟨a,b,ab,ae,be⟩ := image_kpair_pull_l K ZE.1 e.map e.inj e.full (eq.symm ▸ pp)
    obtain rfl := e.inj ae
    exact ⟨b,⟨q,ab,qf⟩,be⟩
  refine ⟨Q,C,T,⟨rp.map.projection,?_ ,?_,?_⟩⟩
  · intro a ac
    obtain ⟨f,fa⟩ := (rp.map.range a).mp ac
    exact ⟨f,rp.map.projection.input_mem_of_pairMember fa,fa⟩
  · intro f g a b fa gb
    rw [rp_kernel_l JE ZE.1 filter.base_l rp.map fa gb]
    constructor
    · rintro ⟨A,au,hit⟩
      obtain ⟨p,ph,pa⟩ := pick au
      refine ⟨p,ph,?_⟩
      intro x xp
      obtain ⟨y,yV,xy,xy'⟩ := hit (e.map x) (pa _ (e.mem.mpr xp))
      obtain ⟨z,xz,eq⟩ := out (f:=f) x y xy
      exact ⟨z,xz,(ent x z g).mpr (eq.symm ▸ xy')⟩
    · rintro ⟨p,ph,hit⟩
      refine ⟨e.map p,sent ph,?_⟩
      intro x xp
      obtain ⟨t,tp,rfl⟩ := (e.full p x).mp xp
      obtain ⟨y,ty,ty'⟩ := hit t tp
      have tyE := (ent t y f).mp ty
      exact ⟨e.map y,(funs (e.map f) (rp.map.projection.input_mem_of_pairMember fa)).bound_l tyE |>.2,
        tyE,(ent t y g).mp ty'⟩
  · intro f g a b fa gb
    change E.PairMember JE a b T ↔ _
    rw [rp.relation _ _ _ _ fa gb]
    constructor
    · rintro ⟨A,au,hit⟩
      obtain ⟨p,ph,pa⟩ := pick au
      refine ⟨p,ph,?_⟩
      intro x xp
      obtain ⟨y,yV,z,zV,xy,xz,yz⟩ := hit (e.map x) (pa _ (e.mem.mpr xp))
      obtain ⟨r,xr,er⟩ := out (f:=f) x y xy
      obtain ⟨s,xs,es⟩ := out (f:=g) x z xz
      exact ⟨r,s,xr,xs,e.mem.mp (er.symm ▸ es.symm ▸ ((tr y z).mp yz).2.2)⟩
    · rintro ⟨p,ph,hit⟩
      refine ⟨e.map p,sent ph,?_⟩
      intro x xp
      obtain ⟨t,tp,rfl⟩ := (e.full p x).mp xp
      obtain ⟨y,z,ty,tz,yz⟩ := hit t tp
      have tyE := (ent t y f).mp ty
      have tzE := (ent t z g).mp tz
      have yV := (funs (e.map f) (rp.map.projection.input_mem_of_pairMember fa)).bound_l tyE |>.2
      have zV := (funs (e.map g) (rp.map.projection.input_mem_of_pairMember gb)).bound_l tzE |>.2
      exact ⟨e.map y,yV,e.map z,zV,tyE,tzE,(tr _ _).mpr ⟨yV,zV,e.mem.mpr yz⟩⟩
#print axioms positive_factor_quotient
end UltimateL.RouteCol
