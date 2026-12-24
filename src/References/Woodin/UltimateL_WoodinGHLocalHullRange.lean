import UltimateL_WoodinGHLocalNameStorage
import UltimateL_WoodinGHVoteLowRetract

/-! A run physically in the Jensen carrier can be enumerated there by
one real parameter. The two real coordinates specify the (internal)
stage and the input to its named chart. Taking a rudimentary range
produces both the hull and its genuine real cover in the carrier. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem hullPair_delta {n} (w f g x y c : Term n) :
    (ghCodePair_m w f g x y c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

/-- Take the first digit of the first component as an internal stage
number and the second component as the unmodified real input. -/
private set_predicate GhHullUnionVal / ghHullUnionVal_m (w R f g z Q V r y) in M :=
  ⟪∃ a ∈ R, ∃ b ∈ R, ∃ i ∈ w, ∃ G ∈ V, GhCodePair(w,f,g,a,b,r) ∧
    rd_entry0_sat_l(z,i,a) ∧ rd_entry0_sat_l(i,G,Q) ∧ rd_entry0_sat_l(b,y,G)⟫

private theorem hullUnionVal_delta {n} (w R f g z Q V r y : Term n) :
    (ghHullUnionVal_m w R f g z Q V r y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (hullPair_delta ..)
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))

private set_predicate GhHullUnionRow / ghHullUnionRow_m (w R C f g z Q V p) in M :=
  ⟪∃ r ∈ R, ∃ y ∈ C, kpair0_sat_l(p,r,y) ∧ GhHullUnionVal(w,R,f,g,z,Q,V,r,y)⟫

private theorem hullUnionRow_delta {n} (w R C f g z Q V p : Term n) :
    (ghHullUnionRow_m w R C f g z Q V p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (hullUnionVal_delta ..)))

include Z in
set_option maxHeartbeats 1800000 in
theorem gh_local_hull_range {w R C f g z Q V β S X : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (zw : M.mem z w)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β X)
    (rX : M.mem R X) (cX : M.mem C X) (qX : M.mem Q X)
    (qf : M.IsSetFunctionFromTo J Q w V)
    (fn : ∀ G, M.mem G V → M.IsSetFunctionFromTo J G R C) :
    ∃ H F, M.mem H X ∧ M.mem F X ∧ M.MemberSubset H C ∧ M.IsSetFunctionFromTo J F R H ∧
      M.IsSetSurjectiveOnto J F R H ∧
      ∀ y, M.mem y H ↔ ∃ i, M.mem i w ∧ ∃ G, Rd_entry_d i G Q ∧ ∃ r, M.mem r R ∧ Rd_entry_d r y G := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS up.2
  have rud := plain_jensen_limit_rud Z lim up
  obtain ⟨_,_,wX,_⟩ := gh_rud_closed_real_core Z real rud rX
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  obtain ⟨P,pX,prod⟩ := gh_club_product Z rud rX cX
  obtain ⟨V',vX,vg⟩ := rud.exists_l K .range qX qX qX
  have vr F : M.mem F V' ↔ ∃ i, Rd_entry_d i F Q := vg F
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ ghHullUnionRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ hullUnionRow_delta .. }
  let ρ : Env M 8 := ⟨fun i => [w,R,C,f,g,z,Q,V'].get i,fun _ => w⟩
  obtain ⟨F,fx,filter⟩ := plain_jensen_limit_separation Z lim trS up pX φ ρ
    (Fin.cases wX (Fin.cases rX (Fin.cases cX (Fin.cases (tr R rX f fr) (Fin.cases (tr R rX g gr)
      (Fin.cases (tr w wX z zw) (Fin.cases qX (Fin.cases vX (fun i => i.elim0)))))))))
  have spec p : M.mem p F ↔ M.mem p P ∧ GhHullUnionRow (M := M) w R C f g z Q V' p := by
    rw [filter]; simp only [schema_read,φ,ghHullUnionRow_sat_l Z.1]; rfl
  have row r y : Rd_entry_d r y F ↔ M.mem r R ∧ M.mem y C ∧ GhHullUnionVal (M := M) w R f g z Q V' r y := by
    constructor
    · rintro ⟨p,hp,pf⟩
      obtain ⟨_,s,sr,x,xc,hp',h⟩ := (spec p).mp pf
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M hp hp'
      exact ⟨sr,xc,h⟩
    · rintro ⟨rr,yc,h⟩
      obtain ⟨p,hp⟩ := J.total r y
      exact ⟨p,hp,(spec p).mpr ⟨(prod p).mpr ⟨r,rr,y,yc,hp⟩,r,rr,y,yc,hp,h⟩⟩
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have fr' a (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l K af)
  have total r (rr : M.mem r R) : ∃ y, M.mem y C ∧ GhHullUnionVal (M := M) w R f g z Q V' r y ∧
      ∀ y', GhHullUnionVal (M := M) w R f g z Q V' r y' → y = y' := by
    obtain ⟨a,b,af,bf,pack⟩ := gh_unpair_real Z idx (rf r rr)
    obtain ⟨i,iw,zi⟩ := af.2.1 z zw
    obtain ⟨G,gv,ig⟩ := qf.2.2 i iw
    have gF := fn G gv
    obtain ⟨y,yc,by'⟩ := gF.2.2 b (fr' b bf)
    refine ⟨y,yc,⟨a,fr' a af,b,fr' b bf,i,iw,G,(vr G).mpr ⟨i,ig⟩,pack,zi,ig,by'⟩,?_⟩
    rintro y' ⟨a',ar',b',br',i',_,G',_,pack',zi',ig',by''⟩
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx af bf (rf a' ar') (rf b' br') pack pack'
    have ie := (fn0_function_l K af).1.2 z i i' zi zi'
    subst i'
    have ge := qf.1.2 i G G' ig ig'
    subst G'
    exact gF.1.2 b y y' by' by''
  have fF : M.IsSetFunctionFromTo J F R C := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro p pf
      obtain ⟨_,a,_,y,_,hp,_⟩ := (spec p).mp pf
      exact ⟨a,y,hp⟩
    · intro r y y' ry ry'
      have u := (row r y).mp ry
      obtain ⟨x,_,_,uniq⟩ := total r u.1
      exact (uniq y u.2.2).symm.trans (uniq y' ((row r y').mp ry').2.2)
    · intro r
      refine ⟨?_,fun ⟨y,ry⟩ => ((row r y).mp ry).1⟩
      intro rr
      obtain ⟨y,yc,ry,_⟩ := total r rr
      exact ⟨y,(row r y).mpr ⟨rr,yc,ry⟩⟩
    · intro r rr
      obtain ⟨y,yc,ry,_⟩ := total r rr
      exact ⟨y,yc,(row r y).mpr ⟨rr,yc,ry⟩⟩
  obtain ⟨H,hX,range⟩ := rud.exists_l K .range fx fx fx
  have hit y : M.mem y H ↔ ∃ a, Rd_entry_d a y F := range y
  have fin : M.IsSetFunctionFromTo J F R H :=
    ⟨fF.1,fF.2.1,fun r rr => by
      obtain ⟨y,_,ry⟩ := fF.2.2 r rr
      exact ⟨y,(hit y).mpr ⟨r,ry⟩,ry⟩⟩
  refine ⟨H,F,hX,fx,(fun y hy => by
    obtain ⟨r,ry⟩ := (hit y).mp hy
    exact fF.output_mem_of_pairMember ry),fin,(fun y hy => by
    obtain ⟨r,ry⟩ := (hit y).mp hy
    exact ⟨r,fF.input_mem_of_pairMember ry,ry⟩),?_⟩
  intro y
  constructor
  · intro yh
    obtain ⟨r,ry⟩ := (hit y).mp yh
    obtain ⟨_,_,a,_,b,br,i,iw,G,_,_,_,ig,by'⟩ := (row r y).mp ry
    exact ⟨i,iw,G,ig,b,br,by'⟩
  · rintro ⟨i,iw,G,ig,b,br,by'⟩
    obtain ⟨a,af,ac⟩ := ZF.exists_constantFunction Z J (source := w) iw
    have ar := (real.2 a).mpr af
    obtain ⟨r,pack⟩ := gh_codePair_exists Z real.1 idx (rf a ar) (rf b br)
    have rr := fr' r pack.1
    have yc := (fn G (qf.output_mem_of_pairMember ig)).output_mem_of_pairMember by'
    exact (hit y).mpr ⟨r,(row r y).mpr ⟨rr,yc,a,ar,b,br,i,iw,G,(vr G).mpr ⟨i,ig⟩,pack,
      (ac z i).mpr ⟨zw,rfl⟩,ig,by'⟩⟩

#print axioms gh_local_hull_range
end UltimateL.Intro.RankMarker
