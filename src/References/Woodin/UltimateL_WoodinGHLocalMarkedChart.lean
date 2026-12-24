import UltimateL_WoodinGHFamilyAlternatives
import UltimateL_WoodinGHVoteRootCoherence
import UltimateL_WoodinGHClubWords
import UltimateL_WoodinGHMarkedDiagonal

/-! A real cover on an actual subset of a local Jensen carrier yields
its *marked* membership chart in that Jensen carrier. This does not ask
for ZF in the carrier, nor for the collapse of the subset to belong to it.
Only the old seed and the literal real names are needed to certify the
same fixed test after collapse in the ambient ZF model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem localPair_delta {n} (w f g x y c : Term n) :
    (ghCodePair_m w f g x y c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

private theorem localDispatch_delta {n} (w R f g F a y : Term n) :
    (ghDispatch_m w R f g F a y).IsDelta0 :=
  .disj (.conj (.mem _ _) (localPair_delta ..))
    (.disj (.existsMem _ (.conj (localPair_delta ..) (rd_entry0_delta_l ..)))
      (.conj (.neg (.existsMem _ (localPair_delta ..)))
        (.conj (.neg (.existsMem _ (localPair_delta ..))) (rd_entry0_delta_l ..))))

private set_predicate GhLocalDispatchRow / ghLocalDispatchRow_m (w R f g H F p) in M :=
  ⟪∃ a ∈ R, ∃ y ∈ H, kpair0_sat_l(p,a,y) ∧ GhDispatch(w,R,f,g,F,a,y)⟫

private theorem localDispatchRow_delta {n} (w R f g H F p : Term n) :
    (ghLocalDispatchRow_m w R f g H F p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (localDispatch_delta ..)))

private theorem localForwardEdge_delta {n} (w R f g H F c : Term n) :
    (ghForwardEdge_m w R f g H F c).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (localPair_delta ..)
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem _ _)))))))

variable {w R f g H F S X β : M.Domain}

include Z in
private theorem localDispatch_total (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (all : M.MemberSubset R H) (fn : M.IsSetFunctionFromTo J F R H)
    (aR : M.mem a R) :
    ∃ y, M.mem y H ∧ GhDispatch (M := M) w R f g F a y ∧
      ∀ z, GhDispatch (M := M) w R f g F a z → y = z := by
  have ne := gh_index_distinct Z real.1 idx
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  by_cases fst : ∃ x, M.mem x R ∧ GhCodePair w f g x f a
  · obtain ⟨x,xr,xa⟩ := fst
    refine ⟨x,all x xr,.inl ⟨xr,xa⟩,?_⟩
    rintro y (⟨yr,ya⟩|⟨u,ur,ua,_⟩|⟨no,_⟩)
    · exact (gh_codePair_inj Z idx (rf x xr) idx.fst (rf y yr) idx.fst xa ya).1
    · exact (ne (gh_codePair_inj Z idx (rf x xr) idx.fst (rf u ur) idx.snd xa ua).2).elim
    · exact (no ⟨x,xr,xa⟩).elim
  by_cases snd : ∃ x, M.mem x R ∧ GhCodePair w f g x g a
  · obtain ⟨x,xr,xa⟩ := snd
    obtain ⟨y,yy,xy⟩ := fn.2.2 x xr
    refine ⟨y,yy,.inr (.inl ⟨x,xr,xa,xy⟩),?_⟩
    rintro z (⟨zr,za⟩|⟨u,ur,ua,uz⟩|⟨_,no,_⟩)
    · exact (fst ⟨z,zr,za⟩).elim
    · have eq := (gh_codePair_inj Z idx (rf x xr) idx.snd (rf u ur) idx.snd xa ua).1
      exact fn.1.2 x y z xy (eq.symm ▸ uz)
    · exact (no ⟨x,xr,xa⟩).elim
  obtain ⟨y,yy,ay⟩ := fn.2.2 a aR
  refine ⟨y,yy,.inr (.inr ⟨fst,snd,ay⟩),?_⟩
  rintro z (⟨zr,za⟩|⟨u,ur,ua,_⟩|⟨_,_,az⟩)
  · exact (fst ⟨z,zr,za⟩).elim
  · exact (snd ⟨u,ur,ua⟩).elim
  · exact fn.1.2 a y z ay az

include Z in
set_option maxHeartbeats 1200000 in
/-- There is a real cover with literal names in X, not just a map made in ZF outside X. -/
theorem gh_local_marked_surjection (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (lev : Ja_d S β X)
    (rX : M.mem R X) (hX : M.mem H X) (fX : M.mem F X)
    (all : M.MemberSubset R H) (fn : M.IsSetFunctionFromTo J F R H)
    (onto : M.IsSetSurjectiveOnto J F R H) :
    ∃ G, M.mem G X ∧ M.IsSetFunctionFromTo J G R H ∧ M.IsSetSurjectiveOnto J G R H ∧
      GhLiteralAnchors (M := M) w R f g G := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wX,_⟩ := gh_rud_closed_real_core Z real rud rX
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  obtain ⟨D,dX,prod⟩ := gh_club_product Z rud rX hX
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ ghLocalDispatchRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ localDispatchRow_delta .. }
  let ρ : Env M 6 := ⟨fun i => [w,R,f,g,H,F].get i,fun _ => w⟩
  obtain ⟨G,gX,filter⟩ := plain_jensen_limit_separation Z lim trS lev dX φ ρ
    (Fin.cases wX (Fin.cases rX (Fin.cases (tr R rX f fr) (Fin.cases (tr R rX g gr)
      (Fin.cases hX (Fin.cases fX (fun i => i.elim0)))))))
  have spec p : M.mem p G ↔ M.mem p D ∧ GhLocalDispatchRow (M := M) w R f g H F p := by
    rw [filter]; simp only [schema_read,φ,ghLocalDispatchRow_sat_l Z.1]; rfl
  have read a y : Rd_entry_d a y G ↔
      M.mem a R ∧ M.mem y H ∧ GhDispatch (M := M) w R f g F a y := by
    constructor
    · rintro ⟨p,hp,pg⟩
      obtain ⟨_,b,br,z,zh,hp',h⟩ := (spec p).mp pg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp hp'
      exact ⟨br,zh,h⟩
    · rintro ⟨ar,yh,h⟩
      obtain ⟨p,hp⟩ := J.total a y
      exact ⟨p,hp,(spec _).mpr ⟨(prod p).mpr ⟨a,ar,y,yh,hp⟩,a,ar,y,yh,hp,h⟩⟩
  have gf : M.IsSetFunctionFromTo J G R H := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro p pg
      obtain ⟨_,a,_,y,_,h,_⟩ := (spec _).mp pg
      exact ⟨a,y,h⟩
    · intro a y z ay az
      have ard := (read a y).mp ay
      obtain ⟨t,_,_,uniq⟩ := localDispatch_total Z real idx all fn ard.1
      exact (uniq y ard.2.2).symm.trans (uniq z ((read a z).mp az).2.2)
    · intro a
      refine ⟨?_,fun ⟨y,ay⟩ => ((read a y).mp ay).1⟩
      intro ar
      obtain ⟨y,yh,h,_⟩ := localDispatch_total Z real idx all fn ar
      exact ⟨y,(read a y).mpr ⟨ar,yh,h⟩⟩
    · intro a ar
      obtain ⟨y,yh,h,_⟩ := localDispatch_total Z real idx all fn ar
      exact ⟨y,yh,(read a y).mpr ⟨ar,yh,h⟩⟩
  refine ⟨G,gX,gf,?_,?_⟩
  · intro y yh
    obtain ⟨a,ar,ay⟩ := onto y yh
    obtain ⟨b,hb⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K ((real.2 a).mp ar)) idx.snd
    have br := (real.2 b).mpr (fn0_function_l K hb.1)
    exact ⟨b,br,(read b y).mpr ⟨br,yh,.inr (.inl ⟨a,ar,hb,ay⟩)⟩⟩
  · intro a b ar hab
    have br := (real.2 b).mpr (fn0_function_l K hab.1)
    exact (read b a).mpr ⟨br,all a ar,.inl ⟨ar,hab⟩⟩

include Z in
set_option maxHeartbeats 1300000 in
/-- The exact real membership graph of a cover already in X is in X.
The range H itself need not be transitive. -/
theorem gh_local_forward_code (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (lev : Ja_d S β X)
    (rX : M.mem R X) (hX : M.mem H X) (fX : M.mem F X)
    (fn : M.IsSetFunctionFromTo J F R H) :
    ∃ E P, M.mem E X ∧ M.MemberSubset E R ∧
      (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c E) ∧
      ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F →
        (Rd_entry_d a b P ↔ M.mem u v) := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS lev.2
  obtain ⟨_,_,wX,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rX
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  let φ : Delta0UnarySchema 6 := {
    code := closedₛ ghForwardEdge_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) .newest
    delta0 := deltaₛ localForwardEdge_delta .. }
  let ρ : Env M 6 := ⟨fun i => [w,R,f,g,H,F].get i,fun _ => w⟩
  obtain ⟨E,eX,filter⟩ := plain_jensen_limit_separation Z lim trS lev rX φ ρ
    (Fin.cases wX (Fin.cases rX (Fin.cases (tr R rX f fr) (Fin.cases (tr R rX g gr)
      (Fin.cases hX (Fin.cases fX (fun i => i.elim0)))))))
  have law c : M.mem c E ↔ M.mem c R ∧ GhForwardEdge (M := M) w R f g H F c := by
    rw [filter]; simp only [schema_read,φ,ghForwardEdge_sat_l Z.1]; rfl
  obtain ⟨P,_,read⟩ := hc_name_edges Z (R := R) (ω := w) (f := f) (g := g) (E := E)
  refine ⟨E,P,eX,(fun c ec => ((law c).mp ec).1),read,?_⟩
  intro a b x y ax by'
  have ar := fn.input_mem_of_pairMember ax
  have br := fn.input_mem_of_pairMember by'
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  constructor
  · intro ab
    obtain ⟨_,_,c,pc,ce⟩ := (read a b).mp ab
    obtain ⟨_,a',ar',b',br',x',_,y',_,pc',ax',by'',xy⟩ := (law c).mp ce
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf a' ar') (rf b' br') pc pc'
    exact (fn.1.2 _ x' x ax' ax) ▸ ((fn.1.2 _ y' y by'' by') ▸ xy)
  · intro xy
    obtain ⟨c,pc⟩ := gh_codePair_exists Z real.1 idx (rf a ar) (rf b br)
    have cr := (real.2 c).mpr (fn0_function_l K pc.1)
    exact (read a b).mpr ⟨ar,br,c,pc,(law c).mpr ⟨cr,a,ar,b,br,x,
      fn.output_mem_of_pairMember ax,y,fn.output_mem_of_pairMember by',pc,ax,by',xy⟩⟩

include Z in
set_option maxHeartbeats 1700000 in
/-- The exact graph is kept in X even if the collapsed function itself is
only computed in the ambient ZF model. DC is needed there for trace
verification, not for constructing either local graph. -/
theorem gh_local_fixed_test_of_named_collapse {A T L x : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S β X)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S) (sX : M.mem S X)
    (hX : M.mem H X) (fX : M.mem F X)
    (all : M.MemberSubset R H) (fn : M.IsSetFunctionFromTo J F R H)
    (onto : M.IsSetSurjectiveOnto J F R H)
    (tt : M.TransitiveSet T) (collapse : Mc_iso_d H T L)
    (fix : ∀ y, M.mem y R → Rd_entry_d y y L)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (root : GhNativeRootDecoder (M := M) T x decode) :
    ∃ E, M.mem E X ∧ M.MemberSubset E R ∧ GhFixedGoal (M := M) x f g E R := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) seed.transitive lev.2
  have rS : M.mem R S := by
    obtain ⟨p,pa,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pa R).mpr (.inr rfl))
  have rX := tr S sX R rS
  obtain ⟨G,gX,gF,gO,mark⟩ := gh_local_marked_surjection Z real idx lim seed.transitive lev rX hX fX all fn onto
  obtain ⟨E,P,eX,er,read,edge⟩ := gh_local_forward_code Z real idx lim seed.transitive lev rX hX gX gF
  have cmp := collapse.bijection_l K
  obtainₛ D,dF,defn := ⟪L ∘ G⟫ via gF,cmp.1.1
  have dO : M.IsSetSurjectiveOnto J D R T := by
    intro y yt
    obtain ⟨z,zH,zy⟩ := cmp.2 y yt
    obtain ⟨a,aq,az⟩ := gO z zH
    exact ⟨a,aq,(defn a y).mpr ⟨aq,z,az,zy⟩⟩
  have de a b u v (au : Rd_entry_d a u D) (bv : Rd_entry_d b v D) :
      Rd_entry_d a b P ↔ M.mem u v := by
    obtain ⟨_,z,az,zu⟩ := (defn a u).mp au
    obtain ⟨_,s,bs,sv⟩ := (defn b v).mp bv
    exact (edge a b z s az bs).trans (collapse.member z s u v zu sv)
  have wc : Wc_map_d R P T D := by
    refine ⟨tt,fn0_of_function_l K dF,dO,?_⟩
    intro b _ y _ by' x xt
    constructor
    · intro xy
      obtain ⟨a,ar,ax⟩ := dO x xt
      exact ⟨a,ar,(de a b x y ax by').mpr xy,ax⟩
    · rintro ⟨a,_,ab,ax⟩
      exact (de a b x y ax by').mp ab
  have literal : GhLiteralAnchors (M := M) w R f g D := by
    intro y a yr ya
    have ay := mark y a yr ya
    exact (defn a y).mpr ⟨gF.input_mem_of_pairMember ay,y,ay,fix y yr⟩
  exact ⟨E,eX,er,gh_trace_of_native_decoder_data Z real dc idx xr er decode decode_closed
    ⟨P,T,D,A,S,wc,read,de,literal,ar,seed,⟨st,ready⟩,root⟩⟩

include Z in
/-- Applied to an actual minimal solution, a locally named smaller shell
is impossible. The conclusion uses the original signed minimum on the
single fixed test, not a new minimum for a renamed graph. -/
theorem gh_fixed_min_excludes_local_solution {E I x : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (finite : Fseq_space_d J w w I) (xr : M.mem x R)
    (er : M.MemberSubset E R)
    (least : ∀ B, M.MemberSubset B R → GhFixedGoal (M := M) x f g B R →
      GhSignedReducible Z R I E B)
    {A P D : M.Domain} (seed : Seed (M := M) A R S)
    (sX : M.mem S X) (ready : GhReadyAt (M := M) S X sX)
    (wf : Wc_map_d R P X D)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v, Rd_entry_d a u D → Rd_entry_d b v D → (Rd_entry_d a b P ↔ M.mem u v))
    (literal : GhLiteralAnchors (M := M) w R f g D) :
    ¬ ∃ B, M.mem B X ∧ M.MemberSubset B R ∧ GhFixedGoal (M := M) x f g B R := by
  intro ⟨B,bX,br,hit⟩
  have rS : M.mem R S := by
    obtain ⟨p,pa,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pa R).mpr (.inr rfl))
  have all := wf.transitive R (wf.transitive S sX R rS)
  have choice := gh_choice_of_dc Z real.1 ⟨x,xr⟩ dc
  have mark := gh_literal_anchors_mark Z real choice all wf edge literal
  have strict := gh_marked_strict_above_level Z real idx choice wf edge read mark sX rS ready seed.transitive er bX
  exact gh_not_reverse_of_wadge_strict Z real finite er strict (least B br hit)

#print axioms gh_local_fixed_test_of_named_collapse
#print axioms gh_fixed_min_excludes_local_solution
#print axioms gh_local_marked_surjection
#print axioms gh_local_forward_code
end UltimateL.Intro.RankMarker
