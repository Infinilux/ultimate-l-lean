import UltimateL_WoodinGHLarsonOldPairCode
import UltimateL_WoodinGHLarsonAlmostDisjointCCC
import UltimateL_WoodinGHLarsonAlmostDisjointSize

import UltimateL_WoodinGHLarsonCollapseCHBound
/-! Reindexing the ground columns produces a genuinely small ccc
forcing, without changing what a code says at an old pair. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel YesMetaZFC.SetTheory.Internal Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable {M N : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_pair_columns_image (e : FullMap M N)
    {w D Y T : M.Domain} (fn : M.IsSetFunctionFromTo J T D Y)
    (rows : Co_ad_rows_d w T) : Co_ad_rows_d (e.map w) (e.map T) := by
  have em {a b} : N.mem (e.map a) (e.map b) ↔ M.mem a b := e.mem
  have pull i r := image_entries_l e.map e.full fn.1.1 i r
  constructor
  · intro i r ir
    obtain ⟨a,b,ab,rfl,rfl⟩ := (pull i r).mp ir
    obtain ⟨sub,inf⟩ := rows.1 a b ab
    refine ⟨?_,?_⟩
    · intro x xb
      obtain ⟨u,ub,rfl⟩ := (e.full b x).mp xb
      exact em.mpr (sub u ub)
    · intro x xw
      obtain ⟨u,uw,rfl⟩ := (e.full w x).mp xw
      obtain ⟨t,tb,ut⟩ := inf u uw
      exact ⟨e.map t,em.mpr tb,em.mpr ut⟩
  · intro i j r s ir js ne
    obtain ⟨a,b,ab,rfl,rfl⟩ := (pull i r).mp ir
    obtain ⟨c,d,cd,rfl,rfl⟩ := (pull j s).mp js
    obtain ⟨n,nw,nr⟩ := rows.2 a c b d ab cd (fun eq => ne (congrArg e.map eq))
    refine ⟨e.map n,em.mpr nw,fun x xb xd => ?_⟩
    obtain ⟨u,ub,rfl⟩ := (e.full b x).mp xb
    exact em.mpr (nr u ub (em.mp xd))

include Z in
theorem gh_larson_pair_code_forcing (C : M.Models ZFC)
    {w κ D Y T H W : M.Domain} (hw : M.IsOmega w) (wk : M.MemberSubset w κ)
    (κinf : M.IsInfiniteCardinal J w κ)
    (chart : M.IsSetBijectionFromTo J H κ D)
    (old : M.IsSetFunctionFromTo J T D Y) (rows : Co_ad_rows_d w T) :
    ∃ T' B Q P R, Fn0_d κ Y T' ∧
      (∀ i z, Rd_entry_d i z T' ↔ ∃ p, Rd_entry_d i p H ∧ Rd_entry_d p z T) ∧
      (∀ i p, Rd_entry_d i p H → (M.mem i B ↔ M.mem p W)) ∧
      M.IsPowerSetOf Q κ ∧ Co_ad_rows_d w T' ∧ Co_code_poset_d K w κ B Y T' P R ∧
      Ccc_d M J w P R P ∧ M.CardinalLessOrEqual J P κ := by
  obtainₛ T',fn,ccomp := ⟪T ∘ H⟫ via chart.1.1,old
  have comp i z : Rd_entry_d i z T' ↔ ∃ p, Rd_entry_d i p H ∧ Rd_entry_d p z T :=
    (ccomp i z).trans ⟨And.right,fun ⟨p,ip,pz⟩ => ⟨chart.1.1.input_mem_of_pairMember ip,p,ip,pz⟩⟩
  obtainₛ B,bb := ⟪i ∈ κ | ∃ p ∈ D, rd_entry0_sat_l(i,p,H) ∧ p ∈ W⟫
  have selector i p (ip : Rd_entry_d i p H) : M.mem i B ↔ M.mem p W := by
    constructor
    · intro ib
      obtain ⟨_,q,_,iq,qW⟩ := (bb i).mp ib
      exact chart.1.1.1.2 i q p iq ip ▸ qW
    · intro pw
      exact (bb i).mpr ⟨chart.1.1.input_mem_of_pairMember ip,p,
        chart.1.1.output_mem_of_pairMember ip,ip,pw⟩
  have valid : Co_ad_rows_d w T' := by
    refine ⟨?_,?_⟩
    · intro i a ia
      obtain ⟨p,ip,pa⟩ := (comp i a).mp ia
      exact rows.1 p a pa
    · intro i j a b ia jb ne
      obtain ⟨p,ip,pa⟩ := (comp i a).mp ia
      obtain ⟨q,jq,qb⟩ := (comp j b).mp jb
      have pq : p ≠ q := fun eq => ne (chart.1.2 i j p ip (eq.symm ▸ jq))
      exact rows.2 p q a b pa qb pq
  obtainₛ Q,pow := ⟪𝒫(κ)⟫
  obtain ⟨P,R,O⟩ := co_code_poset_l K (ZF.separates_l Z) (B:=B) (Y:=Y) (Z:=T') hw wk pow
  exact ⟨T',B,Q,P,R,fn0_of_function_l K fn,comp,selector,pow,valid,O,
    gh_larson_ad_ccc Z C O hw,gh_larson_ad_poset_size Z C O hw wk κinf⟩

include Z in
theorem gh_larson_first_tag (C : M.Models ZFC) {w A κ : M.Domain}
    (pow : M.IsPowerSetOf A w) (first : M.IsHartogsNumber J κ w) : M.CardinalLessOrEqual J κ A := by
  apply Classical.byContradiction
  intro no
  have lower := gh_larson_ground_bound_of_no_hartogs C first no
  have cantor := ZF.cardinalLess_powerSet Z J pow
  exact cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual Z J cantor.1 lower)

include Z in
theorem gh_larson_pair_chart_of_ch {w κ A D f : M.Domain}
    (hw : M.IsOmega w) (κinf : M.IsInfiniteCardinal J w κ) (kpos : ∃ z, M.mem z κ)
    (bije : M.IsSetBijectionFromTo J f κ A) (pairs : M.IsCartesianProduct J D A A) :
    M.Equinumerous J κ D := by
  obtain ⟨z,zk⟩ := kpos
  obtain ⟨a,aA,_⟩ := bije.1.1.2.2 z zk
  obtain ⟨g,gi⟩ := ZF.exists_inverseBijection Z J bije
  have aκ : M.CardinalLessOrEqual J A κ := ⟨g,gi.1⟩
  obtain ⟨d,dd⟩ := ZF.infinite_product_l J Z hw κinf aκ aκ pairs
  obtainₛ (point) f',ff,ed := ⟪i ∈ κ ↦ p ∈ D | ∃ t ∈ A,
    rd_entry0_sat_l(i,t,f) ∧ kpair0_sat_l(p,t,a)⟫ using J
  case value =>
    intro i ik
    obtain ⟨t,tA,it⟩ := bije.1.1.2.2 i ik
    obtain ⟨p,pta⟩ := J.total t a
    refine ⟨p,(pairs p).mpr ⟨t,tA,a,aA,pta⟩,⟨t,tA,it,pta⟩,?_⟩
    rintro q ⟨u,_,iu,qua⟩
    exact J.unique (bije.1.1.1.2 i t u it iu ▸ pta) qua
  have lower : M.IsSetInjectionFromTo J f' κ D := ⟨ff,fun i j p ip jp => by
    obtain ⟨_,t,_,it,pt⟩ := (ed i p).mp ip
    obtain ⟨_,u,_,ju,pu⟩ := (ed j p).mp jp
    have eq := (kpair_injective_l M pt pu).1
    exact bije.1.2 i j t it (eq.symm ▸ ju)⟩
  exact ZF.equinumerous_of_cardinalLessOrEqual Z J ⟨f',lower⟩ ⟨d,dd⟩

#print axioms gh_larson_pair_columns_image
#print axioms gh_larson_pair_code_forcing
#print axioms gh_larson_first_tag
#print axioms gh_larson_pair_chart_of_ch
end UltimateL.Intro.RankMarker
