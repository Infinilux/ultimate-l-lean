import UltimateL_Woodin44FusionFamily
import YesMetaZFC.Model.Forcing.Ground.CheckPool

/-! All local dense sets are covered by the native fusion family;
below-condition dense sets are globalized by adjoining incompatible
conditions. The final family is generic over the actual L, not N. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhCjGlobalDense (P Q A : M.Domain) : Prop :=
  ∀ p, M.mem p P → ∃ q, M.mem q P ∧ M.mem q A ∧ Rd_entry_d q p Q

set_predicate GhCjCompatible / ghCjCompatible_m (P Q p q) in M :=
  ⟪∃ r ∈ P, rd_entry0_sat_l(r,p,Q) ∧ rd_entry0_sat_l(r,q,Q)⟫

include Z in
theorem gh_cj_generic_global_hits {P Q : M.Domain} (ord : Cond_order_d M P Q P)
    {F : M.Domain → Prop}
    (proper : ∀ p, F p → M.mem p P) (inh : ∃ p, F p)
    (up : ∀ p q, F p → M.mem q P → Rd_entry_d p q Q → F q)
    (dir : ∀ p q, F p → F q → ∃ r, F r ∧ Rd_entry_d r p Q ∧ Rd_entry_d r q Q)
    (hits : ∀ A, M.MemberSubset A P → GhCjGlobalDense P Q A →
      ∃ p, F p ∧ M.mem p A) : Generic_d M P Q P F := by
  refine ⟨fun p hp => ⟨proper p hp,fun eq => KP.mem_irrefl_d K P (eq ▸ proper p hp)⟩,
    inh,up,dir,?_⟩
  intro p pf A dn
  obtainₛ B,b := ⟪q ∈ P | q ∈ A ∨ ¬ GhCjCompatible(P,Q,q,p)⟫
  have global : GhCjGlobalDense P Q B := by
    intro q qp
    by_cases compat : GhCjCompatible P Q q p
    · obtain ⟨r,rp,rq,rp'⟩ := compat
      obtain ⟨t,⟨tp,_,tr⟩,ta⟩ := dn r ⟨rp,fun eq => KP.mem_irrefl_d K P (eq ▸ rp),rp'⟩
      exact ⟨t,tp,(b t).mpr ⟨tp,.inl ta⟩,ord.trans t r q tp rp qp tr rq⟩
    · exact ⟨q,qp,(b q).mpr ⟨qp,.inr compat⟩,ord.refl q qp⟩
  obtain ⟨q,qf,qb⟩ := hits B (fun q qb => ((b q).mp qb).1) global
  rcases ((b q).mp qb).2 with qa|no
  · exact ⟨q,qf,qa⟩
  · obtain ⟨r,rf,rq,rp⟩ := dir q p qf pf
    exact (no ⟨r,proper r rf,rq,rp⟩).elim

def GhCjProductMember {L : Structure.{0}} (e : FullMap L M)
    (F H : M.Domain) (p : L.Domain) : Prop :=
  ∃ c d : L.Domain, KPair_d L p c d ∧ M.mem (e.map c) F ∧ M.mem (e.map d) H

include Z in
theorem gh_cj_product_filter_generic {L : Structure.{0}} (W : L.Models ZF) (e : FullMap L M)
    {P Q C O u : L.Domain} {F H : M.Domain}
    (prod : Prod_d W P Q P Q C O) (cord : Cond_order_d L C O C)
    (f : GhCjActualFilter (M:=M) (e.map P) (e.map Q) F (e.map u))
    (h : GhCjActualFilter (M:=M) (e.map P) (e.map Q) H (e.map u))
    (hits : ∀ A : L.Domain, L.MemberSubset A C → GhCjGlobalDense C O A →
      ∃ p, GhCjProductMember e F H p ∧ L.mem p A) :
    Generic_d L C O C (GhCjProductMember e F H) := by
  let I := kp_pair_l (ZF.modelsKP W)
  let entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have proper p (hp : GhCjProductMember e F H p) : L.mem p C := by
    obtain ⟨a,b,pab,af,bh⟩ := hp
    exact (prod.pair p).mpr ⟨a,e.mem.mp (f.sub _ af),b,e.mem.mp (h.sub _ bh),pab⟩
  apply gh_cj_generic_global_hits W cord proper ?_ ?_ ?_ hits
  · obtain ⟨p,puu⟩ := I.total u u
    exact ⟨p,u,u,puu,f.start,h.start⟩
  · intro p q pf qC pq
    have pC := proper p pf
    obtain ⟨a,b,pab,af,bh⟩ := pf
    obtain ⟨c,cP,d,dP,qcd⟩ := (prod.pair q).mp qC
    obtain ⟨ac,bd⟩ := (prod.pair_order_l W pC qC pab qcd).mp pq
    exact ⟨c,d,qcd,f.up _ _ af (e.mem.mpr cP) ((entry a c Q).mp ac),
      h.up _ _ bh (e.mem.mpr dP) ((entry b d Q).mp bd)⟩
  · intro p q pf qf
    have pC := proper p pf
    have qC := proper q qf
    obtain ⟨a,b,pab,af,bh⟩ := pf
    obtain ⟨c,d,qcd,cf,dh⟩ := qf
    obtain ⟨i,iF,ia,ic⟩ := f.dir _ _ af cf
    obtain ⟨j,jH,jb,jd⟩ := h.dir _ _ bh dh
    obtain ⟨i',ip,rfl⟩ := (e.full P i).mp (f.sub i iF)
    obtain ⟨j',jp,rfl⟩ := (e.full P j).mp (h.sub j jH)
    obtain ⟨k,kij⟩ := I.total i' j'
    have kC := (prod.pair k).mpr ⟨i',ip,j',jp,kij⟩
    exact ⟨k,⟨i',j',kij,iF,jH⟩,
      (prod.pair_order_l W kC pC kij pab).mpr ⟨(entry i' a Q).mpr ia,(entry j' b Q).mpr jb⟩,
      (prod.pair_order_l W kC qC kij qcd).mpr ⟨(entry i' c Q).mpr ic,(entry j' d Q).mpr jd⟩⟩

include Z in
/-- Take a genuine local product generic and recover the first
coordinate as a genuine local generic, not just a filter. -/
theorem gh_cj_left_generic {L : Structure.{0}} (W : L.Models ZF) (e : FullMap L M)
    {P Q C O u : L.Domain} {F H : M.Domain}
    (ord : Cond_order_d L P Q P) (prod : Prod_d W P Q P Q C O)
    (f : GhCjActualFilter (M:=M) (e.map P) (e.map Q) F (e.map u))
    (gen : Generic_d L C O C (GhCjProductMember e F H)) :
    Generic_d L P Q P (fun p => M.mem (e.map p) F) := by
  let I := kp_pair_l (ZF.modelsKP W)
  let entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  apply gh_cj_generic_global_hits W ord
    (fun p pf => e.mem.mp (f.sub _ pf)) ⟨u,f.start⟩
    (fun p q pf qp pq => f.up _ _ pf (e.mem.mpr qp) ((entry p q Q).mp pq)) ?_ ?_
  · intro p q pf qf
    obtain ⟨r,rf,rp,rq⟩ := f.dir _ _ pf qf
    obtain ⟨a,ap,rfl⟩ := (e.full P r).mp (f.sub r rf)
    exact ⟨a,rf,(entry a p Q).mpr rp,(entry a q Q).mpr rq⟩
  · intro A sub global
    obtainₛ B,b := ⟪k ∈ C | ∃ p ∈ A, ∃ q ∈ P, kpair0_sat_l(k,p,q)⟫ using I
    have gd : GhCjGlobalDense C O B := by
      intro k kC
      obtain ⟨p,pP,q,qP,kpq⟩ := (prod.pair k).mp kC
      obtain ⟨r,rP,rA,rp⟩ := global p pP
      obtain ⟨l,lrq⟩ := I.total r q
      have lc := (prod.pair l).mpr ⟨r,rP,q,qP,lrq⟩
      exact ⟨l,lc,(b l).mpr ⟨lc,r,rA,q,qP,lrq⟩,
        (prod.pair_order_l W lc kC lrq kpq).mpr ⟨rp,ord.refl q qP⟩⟩
    obtain ⟨k,kg⟩ := gen.inhabited
    obtain ⟨l,lg,lB⟩ := gen.meets k kg B (fun q hq => by
      obtain ⟨r,rc,rb,rq⟩ := gd q hq.1
      exact ⟨r,⟨rc,fun e => KP.mem_irrefl_d (ZF.modelsKP W) C (e ▸ rc),rq⟩,rb⟩)
    obtain ⟨p,q,lpq,pF,qH⟩ := lg
    obtain ⟨_,p',pA,q',qP,lp'q'⟩ := (b l).mp lB
    obtain ⟨rfl,rfl⟩ := I.injective lpq lp'q'
    exact ⟨p,pF,pA⟩

set_predicate GhCjPairDenseRead / ghCjPairDenseRead_m (P Q A) in M :=
  ⟪∀ i ∈ P, ∀ j ∈ P, ∃ a ∈ P, ∃ c ∈ P, ∃ p ∈ A,
    kpair0_sat_l(p,a,c) ∧ rd_entry0_sat_l(a,i,Q) ∧ rd_entry0_sat_l(c,j,Q)⟫

theorem gh_cj_dense_read {P Q A : M.Domain} : GhCjPairDenseRead P Q A ↔ GhCjPairDense (M:=M) P Q A := by
  refine ⟨fun h i j ip jp => ?_,fun h i ip j jp => ?_⟩
  · obtain ⟨a,ap,c,cp,p,pa,pac,ai,cj⟩ := h i ip j jp
    exact ⟨a,c,p,ap,cp,pa,pac,ai,cj⟩
  · obtain ⟨a,c,p,ap,cp,pa,pac,ai,cj⟩ := h i j ip jp
    exact ⟨a,ap,c,cp,p,pa,pac,ai,cj⟩

/-- Full local genericity, in addition to the actual native K' graph.
The explicit globally dense-product hit interface is also exported
for direct use in the original Q negative square forcing proof. -/
theorem gh_cj_fusion_full_model {L : Structure.{0}} (W : L.Models ZF) (e : FullMap L M)
    {w R : M.Domain} (real : Baire_d J w R) (dc : Dc_d J w)
    {P Q C O D u : L.Domain} (uP : L.mem u P)
    (ord : Cond_order_d L P Q P) (prod : Prod_d W P Q P Q C O)
    (cord : Cond_order_d L C O C) (pow : L.IsPowerSetOf D C)
    (small : M.CardinalLessOrEqual J (e.map D) w) :
    ∃ K' V, M.IsPowerSetOf V (e.map P) ∧ Fn0_d R V K' ∧
      (∀ x F, Rd_entry_d x F K' → GhCjActualFilter (M:=M) (e.map P) (e.map Q) F (e.map u) ∧
        Generic_d L P Q P (fun p => M.mem (e.map p) F)) ∧
      (∀ x y F H, Rd_entry_d x F K' → Rd_entry_d y H K' → x≠y →
        Generic_d L C O C (GhCjProductMember e F H)) ∧
      ∀ x y F H, Rd_entry_d x F K' → Rd_entry_d y H K' → x≠y →
        ∀ A : L.Domain, L.MemberSubset A C → GhCjGlobalDense C O A →
          ∃ p c d : L.Domain, L.mem p A ∧ KPair_d L p c d ∧
              M.mem (e.map c) F ∧ M.mem (e.map d) H := by
  let I := kp_pair_l (ZF.modelsKP W)
  let entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have order := image_cond_order_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ord
  have pair := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full prod.pair
  obtain ⟨E,ei⟩ := small
  let P₀ := e.map P
  let Q₀ := e.map Q
  let D₀ := e.map D
  obtainₛ B,b := ⟪A ∈ D₀ | GhCjPairDenseRead(P₀,Q₀,A)⟫
  obtainₛ (point) E',ef,read := ⟪A ∈ B ↦ i ∈ w | rd_entry0_sat_l(A,i,E)⟫ using J
  case value =>
    intro A AB
    obtain ⟨i,iw,ai⟩ := ei.1.2.2 A ((b A).mp AB).1
    exact ⟨i,iw,ai,fun j aj => ei.1.1.2 A i j ai aj⟩
  have ej : M.IsSetInjectionFromTo J E' B w :=
    ⟨ef,fun A A' i ai a'i => ei.2 A A' i ((read A i).mp ai).2 ((read A' i).mp a'i).2⟩
  have bs A (Ab : M.mem A B) : M.MemberSubset A (e.map C) := by
    obtain ⟨A',AD,rfl⟩ := (e.full D A).mp ((b A).mp Ab).1
    intro k kA
    obtain ⟨k',ka,rfl⟩ := (e.full A' k).mp kA
    exact e.mem.mpr ((pow A').mp AD k' ka)
  have bd A (Ab : M.mem A B) := gh_cj_dense_read.mp ((b A).mp Ab).2
  obtain ⟨K',V,v,kfn,filters,hit⟩ := gh_cj_fusion_family Z real dc (e.mem.mpr uP) order pair bs bd ej
  have pairhit x y F H (xf : Rd_entry_d x F K') (yh : Rd_entry_d y H K') (ne : x≠y)
      (A : L.Domain) (sub : L.MemberSubset A C) (global : GhCjGlobalDense C O A) :
      ∃ p c d : L.Domain, L.mem p A ∧ KPair_d L p c d ∧ M.mem (e.map c) F ∧ M.mem (e.map d) H := by
    have Ab : M.mem (e.map A) B := by
      apply (b (e.map A)).mpr
      refine ⟨e.mem.mpr ((pow A).mpr sub),gh_cj_dense_read.mpr ?_⟩
      intro i j ip jp
      obtain ⟨i',ip',rfl⟩ := (e.full P i).mp ip
      obtain ⟨j',jp',rfl⟩ := (e.full P j).mp jp
      obtain ⟨k,kij⟩ := I.total i' j'
      have kc := (prod.pair k).mpr ⟨i',ip',j',jp',kij⟩
      obtain ⟨l,lC,lA,lk⟩ := global k kc
      obtain ⟨a,ap,c,cp,lac⟩ := (prod.pair l).mp lC
      obtain ⟨ai,cj⟩ := (prod.pair_order_l W lC kc lac kij).mp lk
      exact ⟨e.map a,e.map c,e.map l,e.mem.mpr ap,e.mem.mpr cp,e.mem.mpr lA,
        image_kpair_l e.map e.full lac,(entry a i' Q).mp ai,(entry c j' Q).mp cj⟩
    obtain ⟨k,c,d,kA,kcd,cf,dh⟩ := hit x y F H (e.map A) xf yh ne Ab
    obtain ⟨k',kA',rfl⟩ := (e.full A k).mp kA
    obtain ⟨c',d',kc'd',ec,ed⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full kcd
    exact ⟨k',c',d',kA',kc'd',ec.symm ▸ cf,ed.symm ▸ dh⟩
  have pairgen x y F H (xf : Rd_entry_d x F K') (yh : Rd_entry_d y H K') (ne : x≠y) :
      Generic_d L C O C (GhCjProductMember e F H) := by
    apply gh_cj_product_filter_generic Z W e prod cord (filters x F xf) (filters y H yh)
    intro A sub global
    obtain ⟨p,c,d,pA,pcd,cF,dH⟩ := pairhit x y F H xf yh ne A sub global
    exact ⟨p,⟨c,d,pcd,cF,dH⟩,pA⟩
  refine ⟨K',V,v,kfn,?_,pairgen,pairhit⟩
  intro x F xf
  have ff := filters x F xf
  obtain ⟨a,b,c,d,tags⟩ := gh_tags Z real
  obtain ⟨y,yr,ne⟩ : ∃ y, M.mem y R ∧ x≠y := by
    by_cases xa : x=a
    · exact ⟨b,tags.br,xa.symm ▸ tags.ab⟩
    · exact ⟨a,tags.ar,xa⟩
  obtain ⟨H,hv,yh⟩ := kfn.2.1 y yr
  exact ⟨ff,gh_cj_left_generic Z W e ord prod ff (pairgen x y F H xf yh ne)⟩

#print axioms gh_cj_generic_global_hits
#print axioms gh_cj_fusion_full_model
end UltimateL.Intro.RankMarker
