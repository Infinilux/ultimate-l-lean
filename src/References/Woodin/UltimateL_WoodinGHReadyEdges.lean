import UltimateL_WoodinGHReadyInstructions

/-! Both the single-step relation and the accepting relation are actual
sets in the given Jensen limit. The comparison table is the only rank parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R P C F η T S B β a b t u L H x y p q c X f g N z D E : M.Domain}


set_predicate GhLocalGo / ghLocalGo_m (w R L H X P C a b t u p q) in M :=
  ⟪(∃ y ∈ R, GhLocalTag(w,R,L,H,a,p,y,q)) ∨
    (∃ c ∈ R, GhLocalSplit(w,L,H,p,b,c) ∧ ∃ x ∈ R, GhLocalRun(X,P,c,x,q)) ∨
    (∃ c ∈ R, ∃ x ∈ R, GhLocalTag(w,R,L,H,t,p,c,x) ∧
      ∃ v ∈ R, rd_entry0_sat_l(v,x,C) ∧ GhLocalCall(w,R,L,H,X,P,t,c,v,q)) ∨
    (∃ c ∈ R, GhLocalSplit(w,L,H,p,u,c) ∧ ∃ v ∈ R, GhLocalCall(w,R,L,H,X,P,t,c,v,q))⟫

theorem ghLocalGo_delta {n} (w R L H X P C a b t u p q : Term n) :
    (ghLocalGo_m w R L H X P C a b t u p q).IsDelta0 :=
  .disj (.existsMem _ (ghLocalTag_delta ..)) <|
    .disj (.existsMem _ (.conj (ghLocalSplit_delta ..) (.existsMem _ (ghLocalRun_delta ..)))) <|
      .disj (.existsMem _ (.existsMem _ (.conj (ghLocalTag_delta ..)
        (.existsMem _ (.conj (rd_entry0_delta_l ..) (ghLocalCall_delta ..))))))
        (.existsMem _ (.conj (ghLocalSplit_delta ..) (.existsMem _ (ghLocalCall_delta ..))))

theorem gh_local_go (real : Baire_d J w R) (digits : GhDigits Z w L H)
    (prod : ∀ p, M.mem p X ↔ ∃ i j, M.mem i R ∧ M.mem j R ∧ KPair_d M p i j)
    (tags : GhTags (M:=M) R a b t u)
    (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η)
    (cmp : ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y C ↔ GhRankLt (M:=M) η F x y))
    (pr : M.mem p R) (qr : M.mem q R) :
    GhLocalGo (M:=M) w R L H X P C a b t u p q ↔ GhGo Z w R η F P a b t u p q := by
  refine or_congr (exists_congr fun _ => and_congr_right fun yr =>
    gh_local_tag Z real digits tags.ar pr yr qr) (or_congr ?_ (or_congr ?_ ?_))
  · exact exists_congr fun _ => and_congr_right fun cr =>
      and_congr (gh_local_split Z real digits pr tags.br cr)
        (exists_congr fun _ => and_congr_right fun xr => gh_local_run prod cr xr)
  · refine exists_congr fun _ => and_congr_right fun cr =>
      exists_congr fun _ => and_congr_right fun xr =>
        and_congr (gh_local_tag Z real digits tags.tr pr cr xr) ?_
    apply Iff.trans _ (gh_instruction_prior_eq Z ord).symm
    exact exists_congr fun _ => and_congr_right fun vr => and_congr (cmp _ _ vr xr)
      (gh_local_call Z real digits prod tags.tr cr vr)
  · refine exists_congr fun _ => and_congr_right fun cr =>
      and_congr (gh_local_split Z real digits pr tags.ur cr) ?_
    apply Iff.trans _ (gh_final_eq Z fn).symm
    exact exists_congr fun _ => and_congr_right fun vr =>
      gh_local_call Z real digits prod tags.tr cr vr

set_predicate GhLocalAccept / ghLocalAccept_m (w R L H a r) in M :=
  ⟪∃ p ∈ R, ∃ y ∈ R, kpair0_sat_l(r,p,y) ∧ ∃ q ∈ R, GhLocalTag(w,R,L,H,a,p,y,q)⟫

theorem ghLocalAccept_delta {n} (w R L H a r : Term n) :
    (ghLocalAccept_m w R L H a r).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (ghLocalTag_delta ..))))

set_predicate GhLocalEdge / ghLocalEdge_m (w R L H X P C a b t u r) in M :=
  ⟪∃ p ∈ R, ∃ q ∈ R, kpair0_sat_l(r,p,q) ∧ GhLocalGo(w,R,L,H,X,P,C,a,b,t,u,p,q)⟫

theorem ghLocalEdge_delta {n} (w R L H X P C a b t u r : Term n) :
    (ghLocalEdge_m w R L H X P C a b t u r).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (ghLocalGo_delta ..)))

set_option maxHeartbeats 2400000 in
theorem gh_ready_emit (real : Baire_d J w R) (lim : M.IsLimitOrdinal β)
    (trS : M.TransitiveSet S) (lev : Ja_d (M:=M) S β T)
    (rt : M.mem R T) (ar : M.mem a R) :
    ∃ D, M.mem D T ∧ ∀ p y, M.mem p R → M.mem y R →
      (Rd_entry_d p y D ↔ GhEmit Z w R a p y) := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z real rud rt
  obtain ⟨_,xt,prod⟩ := rud.exists_l K .prod rt rt rt
  obtain ⟨L,H,digits,_⟩ := gh_od_clocks Z real.1
  have lt := tr R rt L ((real.2 L).mpr digits.1)
  have ht := tr R rt H ((real.2 H).mpr digits.2.1)
  have at' := tr R rt a ar
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ ghLocalAccept_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ ghLocalAccept_delta .. }
  let ρ : Env M 5 := ⟨fun i => [w,R,L,H,a].get i,fun _ => w⟩
  obtain ⟨D,ut,rd⟩ := plain_jensen_limit_separation Z lim trS lev xt φ ρ
    (Fin.cases wt (Fin.cases rt (Fin.cases lt (Fin.cases ht (Fin.cases at' (fun i => i.elim0))))))
  have law r : φ.toUnarySchema.denote ρ r ↔ GhLocalAccept w R L H a r := by
    simp only [schema_read,φ,ghLocalAccept_sat_l Z.1]
    rfl
  refine ⟨D,ut,fun p y pr yr => ⟨?_,?_⟩⟩
  · rintro ⟨r,py,rD⟩
    obtain ⟨_,_,_,_,tag,q,qr,h⟩ := (law r).mp ((rd r).mp rD).2
    obtain ⟨rfl,rfl⟩ := J.injective py tag
    exact ⟨q,qr,(gh_local_tag Z real digits ar pr yr qr).mp h⟩
  · rintro ⟨q,qr,h⟩
    obtain ⟨r,py⟩ := J.total p y
    exact ⟨r,py,(rd r).mpr ⟨(prod r).mpr ⟨p,y,pr,yr,py⟩,(law r).mpr
      ⟨p,pr,y,yr,py,q,qr,(gh_local_tag Z real digits ar pr yr qr).mpr h⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem gh_ready_go (real : Baire_d J w R) (lim : M.IsLimitOrdinal β)
    (trS : M.TransitiveSet S) (lev : Ja_d (M:=M) S β T)
    (rt : M.mem R T) (pt : M.mem P T) (ct : M.mem C T) (tags : GhTags (M:=M) R a b t u)
    (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η)
    (cmp : ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y C ↔ GhRankLt (M:=M) η F x y)) :
    ∃ E, M.mem E T ∧ ∀ p q, M.mem p R → M.mem q R →
      (Rd_entry_d p q E ↔ GhGo Z w R η F P a b t u p q) := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z real rud rt
  obtain ⟨X,xt,prod⟩ := rud.exists_l K .prod rt rt rt
  obtain ⟨L,H,digits,_⟩ := gh_od_clocks Z real.1
  have lt := tr R rt L ((real.2 L).mpr digits.1)
  have ht := tr R rt H ((real.2 H).mpr digits.2.1)
  have at' := tr R rt a tags.ar
  have bt := tr R rt b tags.br
  have tt := tr R rt t tags.tr
  have ut' := tr R rt u tags.ur
  let φ : Delta0UnarySchema 11 := {
    code := closedₛ ghLocalEdge_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) .newest
    delta0 := deltaₛ ghLocalEdge_delta .. }
  let ρ : Env M 11 := ⟨fun i => [w,R,L,H,X,P,C,a,b,t,u].get i,fun _ => w⟩
  obtain ⟨E,ut,rd⟩ := plain_jensen_limit_separation Z lim trS lev xt φ ρ
    (Fin.cases wt (Fin.cases rt (Fin.cases lt (Fin.cases ht (Fin.cases xt (Fin.cases pt (Fin.cases ct (Fin.cases at' (Fin.cases bt (Fin.cases tt (Fin.cases ut' (fun i => i.elim0))))))))))))
  have law r : φ.toUnarySchema.denote ρ r ↔ GhLocalEdge w R L H X P C a b t u r := by
    simp only [schema_read,φ,ghLocalEdge_sat_l Z.1]
    rfl
  refine ⟨E,ut,fun p q pr qr => ?_⟩
  apply Iff.trans _ (gh_local_go Z real digits prod tags ord fn cmp pr qr)
  constructor
  · rintro ⟨r,pq,rE⟩
    obtain ⟨_,_,_,_,tag,h⟩ := (law r).mp ((rd r).mp rE).2
    obtain ⟨rfl,rfl⟩ := J.injective pq tag
    exact h
  · intro h
    obtain ⟨r,pq⟩ := J.total p q
    exact ⟨r,pq,(rd r).mpr ⟨(prod r).mpr ⟨p,q,pr,qr,pq⟩,(law r).mpr ⟨p,pr,q,qr,pq,h⟩⟩⟩

#print axioms gh_ready_emit
#print axioms gh_ready_go
end UltimateL.Intro.RankMarker
