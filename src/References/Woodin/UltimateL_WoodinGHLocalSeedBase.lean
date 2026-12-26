import UltimateL_WoodinGHLocalSeedChart

/-! An actual base chart in the original Jensen layer. A tagged
copy of the seed chart names every member of S, and a distinct tag
names S itself. There is no assertion that the base chart covers C. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R f g S C FS : M.Domain}
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)

private set_predicate GhLocalSeedBaseRead / ghLocalSeedBaseRead_m (w R f g S FS r y) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,r) ∧
    ((GhEqual(b,f) ∧ rd_entry0_sat_l(a,y,FS)) ∨ (¬ GhEqual(b,f) ∧ GhEqual(y,S)))⟫

private set_predicate GhLocalSeedBaseRow / ghLocalSeedBaseRow_m (w R f g S FS C v) in M :=
  ⟪∃ r ∈ R, ∃ y ∈ C, kpair0_sat_l(v,r,y) ∧ GhLocalSeedBaseRead(w,R,f,g,S,FS,r,y)⟫

private theorem seed_base_pair_delta {n} (w f g a b r : Term n) :
    (ghCodePair_m w f g a b r).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

private theorem seed_base_read_delta {n} (w R f g S FS r y : Term n) :
    (ghLocalSeedBaseRead_m w R f g S FS r y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (seed_base_pair_delta ..)
    (.disj (.conj (.atom ..) (rd_entry0_delta_l ..)) (.conj (.neg (.atom ..)) (.atom ..)))))

private theorem seed_base_row_delta {n} (w R f g S FS C v : Term n) :
    (ghLocalSeedBaseRow_m w R f g S FS C v).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (seed_base_read_delta ..)))

include real idx in
private theorem base_read_at {a b r y : M.Domain} (ar : M.mem a R) (br : M.mem b R)
    (code : GhCodePair w f g a b r) :
    GhLocalSeedBaseRead w R f g S FS r y ↔
      (b=f ∧ Rd_entry_d a y FS) ∨ (b≠f ∧ y=S) := by
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  constructor
  · rintro ⟨a',ar',b',br',code',read⟩
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf a' ar') (rf b' br') code code'
    exact read
  · exact fun read => ⟨a,ar,b,br,code,read⟩

include real idx in
private theorem base_read_total (sC : M.mem S C) (sSub : M.MemberSubset S C)
    (fn : M.IsSetFunctionFromTo J FS R S) {r : M.Domain} (rr : M.mem r R) :
    ∃ y, M.mem y C ∧ GhLocalSeedBaseRead w R f g S FS r y ∧
      ∀ z, GhLocalSeedBaseRead w R f g S FS r z → y=z := by
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  have fr x (xf : Fn0_d w w x) := (real.2 x).mpr (fn0_function_l K xf)
  obtain ⟨a,b,af,bf,pack⟩ := gh_unpair_real Z idx (rf r rr)
  have read (y : M.Domain) := base_read_at (S:=S) (FS:=FS) (y:=y) Z real idx (fr a af) (fr b bf) pack
  by_cases eq : b=f
  · obtain ⟨y,ys,ay⟩ := fn.2.2 a (fr a af)
    refine ⟨y,sSub y ys,(read y).mpr (.inl ⟨eq,ay⟩),fun z h => ?_⟩
    rcases (read z).mp h with ⟨_,az⟩|⟨bf,_⟩
    · exact fn.1.2 a y z ay az
    · exact (bf eq).elim
  · refine ⟨S,sC,(read S).mpr (.inr ⟨eq,rfl⟩),fun z h => ?_⟩
    rcases (read z).mp h with ⟨bf,_⟩|⟨_,zs⟩
    · exact (eq bf).elim
    · exact zs.symm

include real idx in
set_option maxHeartbeats 1400000 in
/-- A Δ₀ subgraph of R × C in the same limit Jensen carrier, built
from the actual seed chart FS. Every seed member and the seed itself
have a name in this chart. -/
theorem gh_local_seed_base_from_chart {β X : M.Domain} (lim : M.IsLimitOrdinal β)
    (trS : M.TransitiveSet S) (up : Ja_d S β X) (rX : M.mem R X) (cX : M.mem C X)
    (sC : M.mem S C) (sSub : M.MemberSubset S C) (fsX : M.mem FS X)
    (fn : M.IsSetFunctionFromTo J FS R S) (onto : M.IsSetSurjectiveOnto J FS R S) :
    ∃ F₀, M.mem F₀ X ∧ M.IsSetFunctionFromTo J F₀ R C ∧
      (∀ s, M.mem s S → ∃ r, M.mem r R ∧ Rd_entry_d r s F₀) ∧
      ∃ r, M.mem r R ∧ Rd_entry_d r S F₀ := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS up.2
  have rud := plain_jensen_limit_rud Z lim up
  have sX := tr C cX S sC
  obtain ⟨_,_,wX,_⟩ := gh_rud_closed_real_core Z real rud rX
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  have fr x (xf : Fn0_d w w x) := (real.2 x).mpr (fn0_function_l K xf)
  have fR := fr f idx.fst
  have gR := fr g idx.snd
  obtain ⟨D,dX,prod⟩ := gh_club_product Z rud rX cX
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ ghLocalSeedBaseRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ seed_base_row_delta .. }
  let ρ : Env M 7 := ⟨fun i => [w,R,f,g,S,FS,C].get i,fun _ => w⟩
  obtain ⟨F,fX,filter⟩ := plain_jensen_limit_separation Z lim trS up dX φ ρ
    (Fin.cases wX (Fin.cases rX (Fin.cases (tr R rX f fR) (Fin.cases (tr R rX g gR)
      (Fin.cases sX (Fin.cases fsX (Fin.cases cX (fun j => j.elim0))))))))
  have cut v : M.mem v F ↔ M.mem v D ∧ GhLocalSeedBaseRow w R f g S FS C v := by
    rw [filter]; simp only [schema_read,φ,ghLocalSeedBaseRow_sat_l Z.1]; rfl
  have read r y : Rd_entry_d r y F ↔ M.mem r R ∧ M.mem y C ∧ GhLocalSeedBaseRead w R f g S FS r y := by
    constructor
    · rintro ⟨v,vp,vf⟩
      obtain ⟨_,r',rr,y',yc,vp',code⟩ := (cut v).mp vf
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vp vp'
      exact ⟨rr,yc,code⟩
    · rintro ⟨rr,yc,code⟩
      obtain ⟨v,vp⟩ := J.total r y
      exact ⟨v,vp,(cut v).mpr ⟨(prod v).mpr ⟨r,rr,y,yc,vp⟩,r,rr,y,yc,vp,code⟩⟩
  have total r (rr : M.mem r R) : ∃ y, M.mem y C ∧ Rd_entry_d r y F := by
    obtain ⟨y,yc,h,_⟩ := base_read_total Z real idx sC sSub fn rr
    exact ⟨y,yc,(read r y).mpr ⟨rr,yc,h⟩⟩
  refine ⟨F,fX,⟨⟨?_,?_⟩,?_,total⟩,?_,?_⟩
  · intro v vf
    obtain ⟨_,r,_,y,_,vp,_⟩ := (cut v).mp vf
    exact ⟨r,y,vp⟩
  · intro r y z ry rz
    obtain ⟨rr,_,a⟩ := (read r y).mp ry
    obtain ⟨t,_,_,same⟩ := base_read_total Z real idx sC sSub fn rr
    exact (same y a).symm.trans (same z ((read r z).mp rz).2.2)
  · intro r
    exact ⟨fun rr => (total r rr).imp fun y h => h.2,fun ⟨y,ry⟩ => ((read r y).mp ry).1⟩
  · intro y ys
    obtain ⟨a,ar,ay⟩ := onto y ys
    obtain ⟨r,code⟩ := gh_codePair_exists Z real.1 idx (rf a ar) idx.fst
    exact ⟨r,fr r code.1,(read r y).mpr ⟨fr r code.1,sSub y ys,
      (base_read_at Z real idx ar fR code).mpr (.inl ⟨rfl,ay⟩)⟩⟩
  · obtain ⟨r,code⟩ := gh_codePair_exists Z real.1 idx idx.fst idx.snd
    have ne : g ≠ f := (gh_index_distinct Z real.1 idx).symm
    exact ⟨r,fr r code.1,(read r S).mpr ⟨fr r code.1,sC,
      (base_read_at Z real idx fR gR code).mpr (.inr ⟨ne,rfl⟩)⟩⟩

include real idx in
theorem gh_local_seed_base {A β X : M.Domain} (lim : M.IsLimitOrdinal β) (up : Ja_d S β X)
    (cX : M.mem C X) (sC : M.mem S C) (sSub : M.MemberSubset S C)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) :
    ∃ F₀, M.mem F₀ X ∧ M.IsSetFunctionFromTo J F₀ R C ∧
      (∀ s, M.mem s S → ∃ r, M.mem r R ∧ Rd_entry_d r s F₀) ∧
      ∃ r, M.mem r R ∧ Rd_entry_d r S F₀ := by
  have ts := seed.transitive
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) ts up.2
  have sX := tr C cX S sC
  have rS : M.mem R S := by
    obtain ⟨p,pa,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pa R).mpr (.inr rfl))
  obtain ⟨FS,fsX,fn,onto⟩ := gh_local_seed_surj Z real idx lim up sX ar seed
  exact gh_local_seed_base_from_chart Z real idx lim ts up (tr S sX R rS) cX sC sSub fsX fn onto

#print axioms gh_local_seed_base_from_chart
#print axioms gh_local_seed_base
end UltimateL.Intro.RankMarker
