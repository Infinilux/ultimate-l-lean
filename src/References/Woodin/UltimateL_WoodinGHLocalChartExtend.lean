import UltimateL_WoodinGHLocalSeedBase

/-! Enlarge an actual real chart in the same Jensen carrier by a
fixed finite list of values. The first tag preserves all old values,
and the second tag names the new value. Old indices need not remain
indices for their old values. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R f g S C FS u : M.Domain}
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)

private set_predicate GhLocalChartAddRead / ghLocalChartAddRead_m (w R f g u FS r y) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, GhCodePair(w,f,g,a,b,r) ∧
    ((GhEqual(b,f) ∧ rd_entry0_sat_l(a,y,FS)) ∨ (¬ GhEqual(b,f) ∧ GhEqual(y,u)))⟫

private set_predicate GhLocalChartAddRow / ghLocalChartAddRow_m (w R f g u FS C v) in M :=
  ⟪∃ r ∈ R, ∃ y ∈ C, kpair0_sat_l(v,r,y) ∧ GhLocalChartAddRead(w,R,f,g,u,FS,r,y)⟫

private theorem chart_add_pair_delta {n} (w f g a b r : Term n) :
    (ghCodePair_m w f g a b r).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

private theorem chart_add_read_delta {n} (w R f g u FS r y : Term n) :
    (ghLocalChartAddRead_m w R f g u FS r y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (chart_add_pair_delta ..)
    (.disj (.conj (.atom ..) (rd_entry0_delta_l ..)) (.conj (.neg (.atom ..)) (.atom ..)))))

private theorem chart_add_row_delta {n} (w R f g u FS C v : Term n) :
    (ghLocalChartAddRow_m w R f g u FS C v).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (chart_add_read_delta ..)))

include real idx in
private theorem chart_add_read_at {a b r y : M.Domain} (ar : M.mem a R) (br : M.mem b R)
    (code : GhCodePair w f g a b r) :
    GhLocalChartAddRead w R f g u FS r y ↔
      (b=f ∧ Rd_entry_d a y FS) ∨ (b≠f ∧ y=u) := by
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  constructor
  · rintro ⟨a',ar',b',br',code',read⟩
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf a' ar') (rf b' br') code code'
    exact read
  · exact fun read => ⟨a,ar,b,br,code,read⟩

include real idx in
private theorem chart_add_read_total (uc : M.mem u C)
    (fn : M.IsSetFunctionFromTo J FS R C) {r : M.Domain} (rr : M.mem r R) :
    ∃ y, M.mem y C ∧ GhLocalChartAddRead w R f g u FS r y ∧
      ∀ z, GhLocalChartAddRead w R f g u FS r z → y=z := by
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  have fr x (xf : Fn0_d w w x) := (real.2 x).mpr (fn0_function_l K xf)
  obtain ⟨a,b,af,bf,pack⟩ := gh_unpair_real Z idx (rf r rr)
  have read (y : M.Domain) := chart_add_read_at (u:=u) (FS:=FS) (y:=y) Z real idx (fr a af) (fr b bf) pack
  by_cases eq : b=f
  · obtain ⟨y,ys,ay⟩ := fn.2.2 a (fr a af)
    refine ⟨y,ys,(read y).mpr (.inl ⟨eq,ay⟩),fun z h => ?_⟩
    rcases (read z).mp h with ⟨_,az⟩|⟨bf,_⟩
    · exact fn.1.2 a y z ay az
    · exact (bf eq).elim
  · refine ⟨u,uc,(read u).mpr (.inr ⟨eq,rfl⟩),fun z h => ?_⟩
    rcases (read z).mp h with ⟨bf,_⟩|⟨_,zs⟩
    · exact (eq bf).elim
    · exact zs.symm

include real idx in
set_option maxHeartbeats 1400000 in
/-- In the actual carrier, adjoin one value to the range of the given chart. -/
theorem gh_local_chart_add {β X : M.Domain} (lim : M.IsLimitOrdinal β)
    (trS : M.TransitiveSet S) (up : Ja_d S β X) (rX : M.mem R X) (cX : M.mem C X)
    (fsX : M.mem FS X) (fn : M.IsSetFunctionFromTo J FS R C) (uc : M.mem u C) :
    ∃ F₀, M.mem F₀ X ∧ M.IsSetFunctionFromTo J F₀ R C ∧
      (∀ r y, Rd_entry_d r y FS → ∃ t, M.mem t R ∧ Rd_entry_d t y F₀) ∧
      ∃ t, M.mem t R ∧ Rd_entry_d t u F₀ := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS up.2
  have rud := plain_jensen_limit_rud Z lim up
  have uX := tr C cX u uc
  obtain ⟨_,_,wX,_⟩ := gh_rud_closed_real_core Z real rud rX
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  have fr x (xf : Fn0_d w w x) := (real.2 x).mpr (fn0_function_l K xf)
  have fR := fr f idx.fst
  have gR := fr g idx.snd
  obtain ⟨D,dX,prod⟩ := gh_club_product Z rud rX cX
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ ghLocalChartAddRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ chart_add_row_delta .. }
  let ρ : Env M 7 := ⟨fun i => [w,R,f,g,u,FS,C].get i,fun _ => w⟩
  obtain ⟨F,fX,filter⟩ := plain_jensen_limit_separation Z lim trS up dX φ ρ
    (Fin.cases wX (Fin.cases rX (Fin.cases (tr R rX f fR) (Fin.cases (tr R rX g gR)
      (Fin.cases uX (Fin.cases fsX (Fin.cases cX (fun j => j.elim0))))))))
  have cut v : M.mem v F ↔ M.mem v D ∧ GhLocalChartAddRow w R f g u FS C v := by
    rw [filter]; simp only [schema_read,φ,ghLocalChartAddRow_sat_l Z.1]; rfl
  have read r y : Rd_entry_d r y F ↔ M.mem r R ∧ M.mem y C ∧ GhLocalChartAddRead w R f g u FS r y := by
    constructor
    · rintro ⟨v,vp,vf⟩
      obtain ⟨_,r',rr,y',yc,vp',code⟩ := (cut v).mp vf
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vp vp'
      exact ⟨rr,yc,code⟩
    · rintro ⟨rr,yc,code⟩
      obtain ⟨v,vp⟩ := J.total r y
      exact ⟨v,vp,(cut v).mpr ⟨(prod v).mpr ⟨r,rr,y,yc,vp⟩,r,rr,y,yc,vp,code⟩⟩
  have total r (rr : M.mem r R) : ∃ y, M.mem y C ∧ Rd_entry_d r y F := by
    obtain ⟨y,yc,h,_⟩ := chart_add_read_total Z real idx uc fn rr
    exact ⟨y,yc,(read r y).mpr ⟨rr,yc,h⟩⟩
  refine ⟨F,fX,⟨⟨?_,?_⟩,?_,total⟩,?_,?_⟩
  · intro v vf
    obtain ⟨_,r,_,y,_,vp,_⟩ := (cut v).mp vf
    exact ⟨r,y,vp⟩
  · intro r y z ry rz
    obtain ⟨rr,_,a⟩ := (read r y).mp ry
    obtain ⟨t,_,_,same⟩ := chart_add_read_total Z real idx uc fn rr
    exact (same y a).symm.trans (same z ((read r z).mp rz).2.2)
  · intro r
    exact ⟨fun rr => (total r rr).imp fun y h => h.2,fun ⟨y,ry⟩ => ((read r y).mp ry).1⟩
  · intro a y ay
    have ar := fn.input_mem_of_pairMember ay
    have yc := fn.output_mem_of_pairMember ay
    obtain ⟨r,code⟩ := gh_codePair_exists Z real.1 idx (rf a ar) idx.fst
    exact ⟨r,fr r code.1,(read r y).mpr ⟨fr r code.1,yc,
      (chart_add_read_at Z real idx ar fR code).mpr (.inl ⟨rfl,ay⟩)⟩⟩
  · obtain ⟨r,code⟩ := gh_codePair_exists Z real.1 idx idx.fst idx.snd
    have ne : g ≠ f := (gh_index_distinct Z real.1 idx).symm
    exact ⟨r,fr r code.1,(read r u).mpr ⟨fr r code.1,uc,
      (chart_add_read_at Z real idx fR gR code).mpr (.inr ⟨ne,rfl⟩)⟩⟩

include real idx in
/-- A fixed external finite list of values in C can be added to the
range of an actual chart. The recursion does not assert internal
countable collection in the Jensen carrier. -/
theorem gh_local_chart_extend {β X : M.Domain} (lim : M.IsLimitOrdinal β)
    (trS : M.TransitiveSet S) (up : Ja_d S β X) (rX : M.mem R X) (cX : M.mem C X)
    (fsX : M.mem FS X) (fn : M.IsSetFunctionFromTo J FS R C)
    (l : List M.Domain) (all : ∀ y ∈ l, M.mem y C) :
    ∃ F₀, M.mem F₀ X ∧ M.IsSetFunctionFromTo J F₀ R C ∧
      (∀ r y, Rd_entry_d r y FS → ∃ t, M.mem t R ∧ Rd_entry_d t y F₀) ∧
      (∀ y ∈ l, ∃ t, M.mem t R ∧ Rd_entry_d t y F₀) := by
  induction l generalizing FS with
  | nil =>
    exact ⟨FS,fsX,fn,fun r _ ry => ⟨r,fn.input_mem_of_pairMember ry,ry⟩,fun _ h => nomatch h⟩
  | cons u l ih =>
    obtain ⟨F,fX,ff,keep,here⟩ := gh_local_chart_add Z real idx lim trS up rX cX fsX fn
      (all u (List.mem_cons_self ..))
    obtain ⟨G,gX,gf,keep',tail⟩ := ih fX ff (fun y hy => all y (List.mem_cons_of_mem _ hy))
    refine ⟨G,gX,gf,fun r y ry => ?_,fun y hy => ?_⟩
    · obtain ⟨t,_,ty⟩ := keep r y ry
      exact keep' t y ty
    · rcases List.mem_cons.mp hy with rfl | yL
      · obtain ⟨t,_,ty⟩ := here
        exact keep' t y ty
      · exact tail y yL

#print axioms gh_local_chart_add
#print axioms gh_local_chart_extend
end UltimateL.Intro.RankMarker
