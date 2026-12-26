import ColumnActualCheck
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def LeftGeneric (U : M.Domain → Prop) (p : M.Domain) : Prop :=
  ∃ q c,U c ∧ KPair_d M c p q
def RightGeneric (U : M.Domain → Prop) (q : M.Domain) : Prop :=
  ∃ p c,U c ∧ KPair_d M c p q

theorem product_generic_factors {P T Q R C L : M.Domain} {U : M.Domain → Prop}
    (po : Cond_order_d M P T P) (qo : Cond_order_d M Q R Q)
    (prod : Prod_d Z P T Q R C L) (gen : Generic_d M C L C U) :
    Generic_d M P T P (LeftGeneric U) ∧
    Generic_d M Q R Q (RightGeneric U) ∧
    ∀ c,U c ↔ ∃ p q,LeftGeneric U p ∧ RightGeneric U q ∧ KPair_d M c p q := by
  have comp c p q (cu : U c) (cp : KPair_d M c p q) : M.mem p P ∧ M.mem q Q :=
    Prod_d.components_l Z prod (gen.proper c cu).1 cp
  have mk p q (pp : M.mem p P) (qq : M.mem q Q) : ∃ c,M.mem c C ∧ KPair_d M c p q := by
    obtain ⟨c,cp⟩ := J.total p q
    exact ⟨c,(prod.pair c).mpr ⟨p,pp,q,qq,cp⟩,cp⟩
  have ord {c d p q r s : M.Domain} (hc : M.mem c C) (hd : M.mem d C) (cp : KPair_d M c p q) (ds : KPair_d M d r s) : Entry_d M c d L ↔ Entry_d M p r T ∧ Entry_d M q s R := Prod_d.pair_order_l Z prod hc hd cp ds
  have choose c (cu : U c) := (prod.pair c).mp (gen.proper c cu).1
  have both c : U c ↔ ∃ p q,LeftGeneric U p ∧ RightGeneric U q ∧ KPair_d M c p q := by
    constructor
    · intro cu; obtain ⟨p,pp,q,qq,cp⟩ := choose c cu
      exact ⟨p,q,⟨q,c,cu,cp⟩,⟨p,c,cu,cp⟩,cp⟩
    · rintro ⟨p,q,⟨q',s,su,sp⟩,⟨p',t,tu,tp⟩,cp⟩
      obtain ⟨v,vu,vs,vt⟩ := gen.directed s t su tu
      obtain ⟨a,ap,b,bq,vp⟩ := choose v vu
      have pq := (comp s p q' su sp).1
      have qq := (comp t p' q tu tp).2
      exact gen.upward v c vu ((prod.pair c).mpr ⟨p,pq,q,qq,cp⟩)
        ((ord (gen.proper v vu).1 ((prod.pair c).mpr ⟨p,pq,q,qq,cp⟩) vp cp).mpr
          ⟨((ord (gen.proper v vu).1 (gen.proper s su).1 vp sp).mp vs).1,
          ((ord (gen.proper v vu).1 (gen.proper t tu).1 vp tp).mp vt).2⟩)
  refine ⟨?_,?_,both⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · rintro p ⟨q,c,cu,cp⟩
      have pp := (comp c p q cu cp).1
      exact ⟨pp,fun eq=>KP.mem_irrefl_d K P (eq ▸ pp)⟩
    · obtain ⟨c,cu⟩ := gen.inhabited
      obtain ⟨p,pp,q,qq,cp⟩ := choose c cu
      exact ⟨p,q,c,cu,cp⟩
    · rintro p r ⟨q,c,cu,cp⟩ rp pr
      have qq := (comp c p q cu cp).2
      obtain ⟨s,sc,sp⟩ := mk r q rp qq
      exact ⟨q,s,gen.upward c s cu sc ((ord (gen.proper c cu).1 sc cp sp).mpr
        ⟨pr,qo.refl q qq⟩),sp⟩
    · rintro p r ⟨q,c,cu,cp⟩ ⟨s,d,du,dp⟩
      obtain ⟨v,vu,vc,vd⟩ := gen.directed c d cu du
      obtain ⟨a,ap,b,bq,vp⟩ := choose v vu
      exact ⟨a,⟨b,v,vu,vp⟩,((ord (gen.proper v vu).1 (gen.proper c cu).1 vp cp).mp vc).1,
        ((ord (gen.proper v vu).1 (gen.proper d du).1 vp dp).mp vd).1⟩
    · rintro p ⟨q,c,cu,cp⟩ D dense
      obtainₛ A,ar := ⟪v ∈ C | ∃ s ∈ D,∃ t ∈ Q,kpair0_sat_l(v,s,t)⟫
      have lift : Dense_d M C L C (fun v=>M.mem v A) c := by
        intro v vc
        obtain ⟨a,ap,b,bq,vp⟩ := (prod.pair v).mp vc.1
        have ac := ((ord vc.1 (gen.proper c cu).1 vp cp).mp vc.2.2).1
        obtain ⟨d,da,dd⟩ := dense a ⟨ap,fun eq=>KP.mem_irrefl_d K P (eq ▸ ap),ac⟩
        obtain ⟨u,uc,up⟩ := mk d b da.1 bq
        exact ⟨u,⟨uc,fun eq=>KP.mem_irrefl_d K C (eq ▸ uc),
          (ord uc vc.1 up vp).mpr ⟨da.2.2,qo.refl b bq⟩⟩,(ar u).mpr ⟨uc,d,dd,b,bq,up⟩⟩
      obtain ⟨v,vu,va⟩ := gen.meets c cu A lift
      obtain ⟨_,s,sd,t,tq,vp⟩ := (ar v).mp va
      exact ⟨s,⟨t,v,vu,vp⟩,sd⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · rintro q ⟨p,c,cu,cp⟩
      have qq := (comp c p q cu cp).2
      exact ⟨qq,fun eq=>KP.mem_irrefl_d K Q (eq ▸ qq)⟩
    · obtain ⟨c,cu⟩ := gen.inhabited
      obtain ⟨p,pp,q,qq,cp⟩ := choose c cu
      exact ⟨q,p,c,cu,cp⟩
    · rintro q r ⟨p,c,cu,cp⟩ rq qr
      have pp := (comp c p q cu cp).1
      obtain ⟨s,sc,sp⟩ := mk p r pp rq
      exact ⟨p,s,gen.upward c s cu sc ((ord (gen.proper c cu).1 sc cp sp).mpr
        ⟨po.refl p pp,qr⟩),sp⟩
    · rintro q r ⟨p,c,cu,cp⟩ ⟨s,d,du,dp⟩
      obtain ⟨v,vu,vc,vd⟩ := gen.directed c d cu du
      obtain ⟨a,ap,b,bq,vp⟩ := choose v vu
      exact ⟨b,⟨a,v,vu,vp⟩,((ord (gen.proper v vu).1 (gen.proper c cu).1 vp cp).mp vc).2,
        ((ord (gen.proper v vu).1 (gen.proper d du).1 vp dp).mp vd).2⟩
    · rintro q ⟨p,c,cu,cp⟩ D dense
      obtainₛ A,ar := ⟪v ∈ C | ∃ s ∈ P,∃ t ∈ D,kpair0_sat_l(v,s,t)⟫
      have lift : Dense_d M C L C (fun v=>M.mem v A) c := by
        intro v vc
        obtain ⟨a,ap,b,bq,vp⟩ := (prod.pair v).mp vc.1
        have bc := ((ord vc.1 (gen.proper c cu).1 vp cp).mp vc.2.2).2
        obtain ⟨d,db,dd⟩ := dense b ⟨bq,fun eq=>KP.mem_irrefl_d K Q (eq ▸ bq),bc⟩
        obtain ⟨u,uc,up⟩ := mk a d ap db.1
        exact ⟨u,⟨uc,fun eq=>KP.mem_irrefl_d K C (eq ▸ uc),
          (ord uc vc.1 up vp).mpr ⟨po.refl a ap,db.2.2⟩⟩,(ar u).mpr ⟨uc,a,ap,d,dd,up⟩⟩
      obtain ⟨v,vu,va⟩ := gen.meets c cu A lift
      obtain ⟨_,s,sp,t,td,vp⟩ := (ar v).mp va
      exact ⟨t,⟨s,v,vu,vp⟩,td⟩
#print axioms product_generic_factors
end UltimateL.RouteCol
