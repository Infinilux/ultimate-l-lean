import UltimateL_WoodinGHLarsonLocalGeneric

/-! Internal reindexing of a local forcing code. Condition addresses and
dense-row addresses use two separate maps; their ordinal domains may overlap. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonRelabelRow / ghLarsonRelabelRow_m (α ep C V) in M :=
  ⟪∀ i, i ∈ V ↔ i ∈ α ∧ ∃ p ∈ C, rd_entry0_sat_l(i,p,ep)⟫

structure GhLarsonOrdinalRelabel
    (w α β P S Q B τ ep er Q' B' τ' : M.Domain) : Prop where
  order : ∀ i j, Rd_entry_d i j Q' ↔
    ∃ p q, Rd_entry_d i p ep ∧ Rd_entry_d j q ep ∧ Rd_entry_d p q Q
  rows : ∀ j V, Rd_entry_d j V B' ↔
    ∃ s C, Rd_entry_d j s er ∧ Rd_entry_d s C B ∧ GhLarsonRelabelRow α ep C V
  name : ∀ i n m, GhLarsonNamePair τ' i n m ↔
    ∃ p, Rd_entry_d i p ep ∧ GhLarsonNamePair τ p n m
  orderPairs : ∀ u, M.mem u Q' → ∃ i j, KPair_d M u i j
  namePairs : ∀ u, M.mem u τ' → ∃ i t n m, KPair_d M u i t ∧ KPair_d M t n m

include Z in
theorem gh_larson_ordinal_relabel
    {w α β P S Q B τ ep er : M.Domain}
    (pf : Fn0_d α P ep) (rf : Fn0_d β S er) (bf : M.IsSetFunction J B)
    (bd : M.IsDomainOf J S B)
    (digits : ∀ p n m, GhLarsonNamePair τ p n m → M.mem n w ∧ M.mem m w) :
    ∃ Q' B' τ', GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er Q' B' τ' ∧
      M.IsSetFunction J B' ∧ M.IsDomainOf J β B' := by
  obtainₛ A,aA := ⟪α × α⟫ using J
  obtainₛ Q',qq := ⟪u ∈ A | ∃ i ∈ α, ∃ j ∈ α, kpair0_sat_l(u,i,j) ∧
    ∃ p q, rd_entry0_sat_l(i,p,ep) ∧ rd_entry0_sat_l(j,q,ep) ∧ rd_entry0_sat_l(p,q,Q)⟫ using J
  have order i j : Rd_entry_d i j Q' ↔
      ∃ p q, Rd_entry_d i p ep ∧ Rd_entry_d j q ep ∧ Rd_entry_d p q Q := by
    constructor
    · rintro ⟨u,hu,uq⟩
      obtain ⟨_,a,_,b,_,hv,rest⟩ := (qq u).mp uq
      obtain ⟨rfl,rfl⟩ := J.injective hu hv
      exact rest
    · rintro ⟨p,q,ip,jq,pq⟩
      have iα := (pf.bound_l ip).1
      have jα := (pf.bound_l jq).1
      obtain ⟨u,hu⟩ := J.total i j
      exact ⟨u,hu,(qq u).mpr ⟨(aA u).mpr ⟨i,iα,j,jα,hu⟩,
        i,iα,j,jα,hu,p,q,ip,jq,pq⟩⟩
  obtainₛ PA,pA := ⟪𝒫(α)⟫
  obtainₛ (point) B',bfn,rr := ⟪j ∈ β ↦ V ∈ PA | ∃ s C,
    rd_entry0_sat_l(j,s,er) ∧ rd_entry0_sat_l(s,C,B) ∧ GhLarsonRelabelRow(α,ep,C,V)⟫ using J
  case value =>
    intro j jβ
    obtain ⟨s,sS,js⟩ := rf.2.1 j jβ
    obtain ⟨C,sC⟩ := (bd s).mp sS
    obtainₛ V,vv := ⟪i ∈ α | ∃ p ∈ C, rd_entry0_sat_l(i,p,ep)⟫ using J
    refine ⟨V,(pA V).mpr (fun i iv => ((vv i).mp iv).1),⟨s,C,js,sC,vv⟩,?_⟩
    rintro V' ⟨s',C',js',sC',vv'⟩
    have es := (fn0_function_l K rf).1.2 j s s' js js'
    subst s'
    have eC := bf.2 s C C' sC sC'
    subst C'
    exact Z.1.eq_of_same_members V V' fun i => (vv i).trans (vv' i).symm
  have rows j V : Rd_entry_d j V B' ↔
      ∃ s C, Rd_entry_d j s er ∧ Rd_entry_d s C B ∧ GhLarsonRelabelRow α ep C V := by
    refine (rr j V).trans ⟨And.right,?_⟩
    rintro ⟨s,C,js,sC,vv⟩
    exact ⟨(rf.bound_l js).1,s,C,js,sC,vv⟩
  obtainₛ W,ww := ⟪w × w⟫ using J
  obtainₛ T,tt := ⟪α × W⟫ using J
  obtainₛ τ',nn := ⟪u ∈ T | ∃ i ∈ α, ∃ d ∈ W, ∃ n ∈ w, ∃ m ∈ w,
    kpair0_sat_l(u,i,d) ∧ kpair0_sat_l(d,n,m) ∧
    ∃ p, rd_entry0_sat_l(i,p,ep) ∧ GhLarsonNamePair(τ,p,n,m)⟫ using J
  have name i n m : GhLarsonNamePair τ' i n m ↔
      ∃ p, Rd_entry_d i p ep ∧ GhLarsonNamePair τ p n m := by
    constructor
    · rintro ⟨d,hd,u,hu,un⟩
      obtain ⟨_,j,_,e,_,a,_,b,_,uv,ev,rest⟩ := (nn u).mp un
      obtain ⟨rfl,rfl⟩ := J.injective hu uv
      obtain ⟨rfl,rfl⟩ := J.injective hd ev
      exact rest
    · rintro ⟨p,ip,np⟩
      obtain ⟨nw,mw⟩ := digits p n m np
      have iα := (pf.bound_l ip).1
      obtain ⟨d,hd⟩ := J.total n m
      obtain ⟨u,hu⟩ := J.total i d
      have dw := (ww d).mpr ⟨n,nw,m,mw,hd⟩
      exact ⟨d,hd,u,hu,(nn u).mpr ⟨(tt u).mpr ⟨i,iα,d,dw,hu⟩,
        i,iα,d,dw,n,nw,m,mw,hu,hd,p,ip,np⟩⟩
  refine ⟨Q',B',τ',⟨order,rows,name,?_,?_⟩,bfn.1,bfn.2.1⟩
  · intro u uq
    obtain ⟨_,i,_,j,_,pair,_⟩ := (qq u).mp uq
    exact ⟨i,j,pair⟩
  · intro u ut
    obtain ⟨_,i,_,t,_,n,_,m,_,pair,tn,_⟩ := (nn u).mp ut
    exact ⟨i,t,n,m,pair,tn⟩

#print axioms gh_larson_ordinal_relabel

include Z in
theorem gh_larson_relabel_order_entry
    {w α β P S Q B τ ep er Q' B' τ' i j p q : M.Domain}
    (rel : GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er Q' B' τ')
    (pf : Fn0_d α P ep) (ip : Rd_entry_d i p ep) (jq : Rd_entry_d j q ep) :
    Rd_entry_d i j Q' ↔ Rd_entry_d p q Q := by
  refine (rel.order i j).trans ⟨?_,fun pq => ⟨p,q,ip,jq,pq⟩⟩
  rintro ⟨a,b,ia,jb,ab⟩
  have e₁ := (fn0_function_l K pf).1.2 i a p ia ip
  have e₂ := (fn0_function_l K pf).1.2 j b q jb jq
  simpa only [e₁,e₂] using ab

include Z in
theorem gh_larson_relabel_name_entry
    {w α β P S Q B τ ep er Q' B' τ' i p n m : M.Domain}
    (rel : GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er Q' B' τ')
    (pf : Fn0_d α P ep) (ip : Rd_entry_d i p ep) :
    GhLarsonNamePair τ' i n m ↔ GhLarsonNamePair τ p n m := by
  refine (rel.name i n m).trans ⟨?_,fun np => ⟨p,ip,np⟩⟩
  rintro ⟨a,ia,na⟩
  exact (fn0_function_l K pf).1.2 i a p ia ip ▸ na

include Z in
theorem gh_larson_ordinal_filter_to_raw
    {w α β P S Q B τ ep er Q' B' τ' A Y G x : M.Domain}
    (rel : GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er Q' B' τ')
    (pf : Fn0_d α P ep) (po : M.IsSetSurjectiveOnto J ep α P) (pi : M.IsSetInjective J ep)
    (ro : M.IsSetSurjectiveOnto J er β S) (bd : M.IsDomainOf J S B)
    (pA : M.MemberSubset α A) (rA : M.MemberSubset β A) (py : M.MemberSubset P Y)
    (g : GhLarsonFilterOn α Q' B' A G) (vx : GhLarsonValueOn w τ' G x) :
    ∃ F, GhLarsonFilterOn P Q B Y F ∧ GhLarsonValueOn w τ F x := by
  obtainₛ F,read := ⟪p ∈ P | ∃ i ∈ G, rd_entry0_sat_l(i,p,ep)⟫ using J
  have get {i p} (ip : Rd_entry_d i p ep) : M.mem p F ↔ M.mem i G := by
    refine ⟨?_,fun ig => (read p).mpr ⟨(pf.bound_l ip).2,i,ig,ip⟩⟩
    rintro pF
    obtain ⟨_,j,jg,jp⟩ := (read p).mp pF
    exact pi j i p jp ip ▸ jg
  have fromOrd {i} (ig : M.mem i G) : ∃ p, M.mem p F ∧ Rd_entry_d i p ep := by
    obtain ⟨p,_,ip⟩ := pf.2.1 i (g.1 i ig)
    exact ⟨p,(get ip).mpr ig,ip⟩
  refine ⟨F,⟨fun p fp => ((read p).mp fp).1,fun p fp => py p ((read p).mp fp).1,?_,?_,?_,?_⟩,?_⟩
  · obtain ⟨i,ig⟩ := g.2.2.1
    obtain ⟨p,pF,_⟩ := fromOrd ig
    exact ⟨p,pF⟩
  · intro p pF q qP _ pq
    obtain ⟨_,i,ig,ip⟩ := (read p).mp pF
    obtain ⟨j,jα,jq⟩ := po q qP
    exact (get jq).mpr (g.2.2.2.1 i ig j jα (pA j jα)
      ((gh_larson_relabel_order_entry Z rel pf ip jq).mpr pq))
  · intro p pF q qF
    obtain ⟨_,i,ig,ip⟩ := (read p).mp pF
    obtain ⟨_,j,jg,jq⟩ := (read q).mp qF
    obtain ⟨k,kg,ki,kj⟩ := g.2.2.2.2.1 i ig j jg
    obtain ⟨r,rF,kr⟩ := fromOrd kg
    exact ⟨r,rF,(gh_larson_relabel_order_entry Z rel pf kr ip).mp ki,
      (gh_larson_relabel_order_entry Z rel pf kr jq).mp kj⟩
  · intro s _ C sC
    obtain ⟨j,jβ,js⟩ := ro s ((bd s).mpr ⟨C,sC⟩)
    obtainₛ V,vv := ⟪i ∈ α | ∃ p ∈ C, rd_entry0_sat_l(i,p,ep)⟫ using J
    obtain ⟨i,ig,iv⟩ := g.2.2.2.2.2 j (rA j jβ) V ((rel.rows j V).mpr ⟨s,C,js,sC,vv⟩)
    obtain ⟨_,p,pC,ip⟩ := (vv i).mp iv
    exact ⟨p,(get ip).mpr ig,pC⟩
  · intro n m
    refine (vx n m).trans ⟨?_,?_⟩
    · rintro ⟨nw,i,ig,ni⟩
      obtain ⟨p,pF,ip⟩ := fromOrd ig
      exact ⟨nw,p,pF,(gh_larson_relabel_name_entry Z rel pf ip).mp ni⟩
    · rintro ⟨nw,p,pF,np⟩
      obtain ⟨_,i,ig,ip⟩ := (read p).mp pF
      exact ⟨nw,i,ig,(gh_larson_relabel_name_entry Z rel pf ip).mpr np⟩

include Z in
theorem gh_larson_raw_filter_to_ordinal
    {w α β P S Q B τ ep er Q' B' τ' A Y F x : M.Domain}
    (rel : GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er Q' B' τ')
    (pf : Fn0_d α P ep) (po : M.IsSetSurjectiveOnto J ep α P) (rf : Fn0_d β S er)
    (pA : M.MemberSubset α A) (py : M.MemberSubset P Y) (sy : M.MemberSubset S Y)
    (g : GhLarsonFilterOn P Q B Y F) (vx : GhLarsonValueOn w τ F x) :
    ∃ G, GhLarsonFilterOn α Q' B' A G ∧ GhLarsonValueOn w τ' G x := by
  obtainₛ G,read := ⟪i ∈ α | ∃ p ∈ F, rd_entry0_sat_l(i,p,ep)⟫ using J
  have get {i p} (ip : Rd_entry_d i p ep) : M.mem i G ↔ M.mem p F := by
    refine ⟨?_,fun pF => (read i).mpr ⟨(pf.bound_l ip).1,p,pF,ip⟩⟩
    rintro ig
    obtain ⟨_,q,qF,iq⟩ := (read i).mp ig
    exact (fn0_function_l K pf).1.2 i q p iq ip ▸ qF
  have fromRaw {p} (pF : M.mem p F) : ∃ i, M.mem i G ∧ Rd_entry_d i p ep := by
    obtain ⟨i,_,ip⟩ := po p (g.1 p pF)
    exact ⟨i,(get ip).mpr pF,ip⟩
  refine ⟨G,⟨fun i ig => ((read i).mp ig).1,fun i ig => pA i ((read i).mp ig).1,?_,?_,?_,?_⟩,?_⟩
  · obtain ⟨p,pF⟩ := g.2.2.1
    obtain ⟨i,ig,_⟩ := fromRaw pF
    exact ⟨i,ig⟩
  · intro i ig j jα _ ij
    obtain ⟨_,p,pF,ip⟩ := (read i).mp ig
    obtain ⟨q,qP,jq⟩ := pf.2.1 j jα
    exact (get jq).mpr (g.2.2.2.1 p pF q qP (py q qP)
      ((gh_larson_relabel_order_entry Z rel pf ip jq).mp ij))
  · intro i ig j jg
    obtain ⟨_,p,pF,ip⟩ := (read i).mp ig
    obtain ⟨_,q,qF,jq⟩ := (read j).mp jg
    obtain ⟨r,rF,rp,rq⟩ := g.2.2.2.2.1 p pF q qF
    obtain ⟨k,kg,kr⟩ := fromRaw rF
    exact ⟨k,kg,(gh_larson_relabel_order_entry Z rel pf kr ip).mpr rp,
      (gh_larson_relabel_order_entry Z rel pf kr jq).mpr rq⟩
  · intro j _ V jV
    obtain ⟨s,C,js,sC,vv⟩ := (rel.rows j V).mp jV
    obtain ⟨p,pF,pC⟩ := g.2.2.2.2.2 s (sy s (rf.bound_l js).2) C sC
    obtain ⟨i,ig,ip⟩ := fromRaw pF
    exact ⟨i,ig,(vv i).mpr ⟨(pf.bound_l ip).1,p,pC,ip⟩⟩
  · intro n m
    refine (vx n m).trans ⟨?_,?_⟩
    · rintro ⟨nw,p,pF,np⟩
      obtain ⟨i,ig,ip⟩ := fromRaw pF
      exact ⟨nw,i,ig,(gh_larson_relabel_name_entry Z rel pf ip).mpr np⟩
    · rintro ⟨nw,i,ig,ni⟩
      obtain ⟨_,p,pF,ip⟩ := (read i).mp ig
      exact ⟨nw,p,pF,(gh_larson_relabel_name_entry Z rel pf ip).mp ni⟩

#print axioms gh_larson_ordinal_filter_to_raw
#print axioms gh_larson_raw_filter_to_ordinal

include Z in
theorem gh_larson_raw_filter_to_ordinal_with_points
    {w α β P S Q B τ ep er Q' B' τ' A Y F x : M.Domain}
    (rel : GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er Q' B' τ')
    (pf : Fn0_d α P ep) (po : M.IsSetSurjectiveOnto J ep α P) (rf : Fn0_d β S er)
    (pA : M.MemberSubset α A) (py : M.MemberSubset P Y) (sy : M.MemberSubset S Y)
    (g : GhLarsonFilterOn P Q B Y F) (vx : GhLarsonValueOn w τ F x) :
    ∃ G, GhLarsonFilterOn α Q' B' A G ∧ GhLarsonValueOn w τ' G x ∧
      ∀ i, M.mem i G ↔ M.mem i α ∧ ∃ p, M.mem p F ∧ Rd_entry_d i p ep := by
  obtainₛ G,read := ⟪i ∈ α | ∃ p ∈ F, rd_entry0_sat_l(i,p,ep)⟫ using J
  have get {i p} (ip : Rd_entry_d i p ep) : M.mem i G ↔ M.mem p F := by
    refine ⟨?_,fun pF => (read i).mpr ⟨(pf.bound_l ip).1,p,pF,ip⟩⟩
    rintro ig
    obtain ⟨_,q,qF,iq⟩ := (read i).mp ig
    exact (fn0_function_l K pf).1.2 i q p iq ip ▸ qF
  have fromRaw {p} (pF : M.mem p F) : ∃ i, M.mem i G ∧ Rd_entry_d i p ep := by
    obtain ⟨i,_,ip⟩ := po p (g.1 p pF)
    exact ⟨i,(get ip).mpr pF,ip⟩
  refine ⟨G,⟨fun i ig => ((read i).mp ig).1,fun i ig => pA i ((read i).mp ig).1,?_,?_,?_,?_⟩,?_,read⟩
  · obtain ⟨p,pF⟩ := g.2.2.1
    obtain ⟨i,ig,_⟩ := fromRaw pF
    exact ⟨i,ig⟩
  · intro i ig j jα _ ij
    obtain ⟨_,p,pF,ip⟩ := (read i).mp ig
    obtain ⟨q,qP,jq⟩ := pf.2.1 j jα
    exact (get jq).mpr (g.2.2.2.1 p pF q qP (py q qP)
      ((gh_larson_relabel_order_entry Z rel pf ip jq).mp ij))
  · intro i ig j jg
    obtain ⟨_,p,pF,ip⟩ := (read i).mp ig
    obtain ⟨_,q,qF,jq⟩ := (read j).mp jg
    obtain ⟨r,rF,rp,rq⟩ := g.2.2.2.2.1 p pF q qF
    obtain ⟨k,kg,kr⟩ := fromRaw rF
    exact ⟨k,kg,(gh_larson_relabel_order_entry Z rel pf kr ip).mpr rp,
      (gh_larson_relabel_order_entry Z rel pf kr jq).mpr rq⟩
  · intro j _ V jV
    obtain ⟨s,C,js,sC,vv⟩ := (rel.rows j V).mp jV
    obtain ⟨p,pF,pC⟩ := g.2.2.2.2.2 s (sy s (rf.bound_l js).2) C sC
    obtain ⟨i,ig,ip⟩ := fromRaw pF
    exact ⟨i,ig,(vv i).mpr ⟨(pf.bound_l ip).1,p,pC,ip⟩⟩
  · intro n m
    refine (vx n m).trans ⟨?_,?_⟩
    · rintro ⟨nw,p,pF,np⟩
      obtain ⟨i,ig,ip⟩ := fromRaw pF
      exact ⟨nw,i,ig,(gh_larson_relabel_name_entry Z rel pf ip).mpr np⟩
    · rintro ⟨nw,i,ig,ni⟩
      obtain ⟨_,p,pF,ip⟩ := (read i).mp ig
      exact ⟨nw,p,pF,(gh_larson_relabel_name_entry Z rel pf ip).mp ni⟩

#print axioms gh_larson_ordinal_filter_to_raw
#print axioms gh_larson_raw_filter_to_ordinal

include Z in
theorem gh_larson_relabel_row_entry
    {w α β P S Q B τ ep er Q' B' τ' i p j s C V : M.Domain}
    (rel : GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er Q' B' τ')
    (pf : Fn0_d α P ep) (rf : Fn0_d β S er) (bf : M.IsSetFunction J B)
    (ip : Rd_entry_d i p ep) (js : Rd_entry_d j s er)
    (sC : Rd_entry_d s C B) (jV : Rd_entry_d j V B') :
    M.mem i V ↔ M.mem p C := by
  obtain ⟨a,D,ja,aD,read⟩ := (rel.rows j V).mp jV
  have e₁ := (fn0_function_l K rf).1.2 j a s ja js
  subst a
  have e₂ := bf.2 s D C aD sC
  subst D
  refine (read i).trans ⟨?_,fun pc => ⟨(pf.bound_l ip).1,p,pc,ip⟩⟩
  rintro ⟨_,q,qc,iq⟩
  exact (fn0_function_l K pf).1.2 i q p iq ip ▸ qc

include Z in
/-- The two genuine internal codes admit exactly the same real values.
The ambient sets need only contain the two appropriate addresses/ranges. -/
theorem gh_larson_ordinal_relabel_same_values
    {w α β P S Q B τ ep er Q' B' τ' A Y : M.Domain}
    (rel : GhLarsonOrdinalRelabel (M:=M) w α β P S Q B τ ep er Q' B' τ')
    (pf : Fn0_d α P ep) (po : M.IsSetSurjectiveOnto J ep α P) (pi : M.IsSetInjective J ep)
    (rf : Fn0_d β S er) (ro : M.IsSetSurjectiveOnto J er β S) (bd : M.IsDomainOf J S B)
    (pA : M.MemberSubset α A) (rA : M.MemberSubset β A)
    (py : M.MemberSubset P Y) (sy : M.MemberSubset S Y) (x : M.Domain) :
    (∃ G, GhLarsonFilterOn α Q' B' A G ∧ GhLarsonValueOn w τ' G x) ↔
      (∃ F, GhLarsonFilterOn P Q B Y F ∧ GhLarsonValueOn w τ F x) := by
  exact ⟨fun ⟨_,g,v⟩ => gh_larson_ordinal_filter_to_raw Z rel pf po pi ro bd pA rA py g v,
    fun ⟨_,f,v⟩ => gh_larson_raw_filter_to_ordinal Z rel pf po rf pA py sy f v⟩

#print axioms gh_larson_raw_filter_to_ordinal_with_points
#print axioms gh_larson_relabel_order_entry
#print axioms gh_larson_relabel_name_entry
#print axioms gh_larson_relabel_row_entry
#print axioms gh_larson_ordinal_relabel_same_values

end UltimateL.Intro.RankMarker
