import ColumnReadyCutNoSurj
import UltimateL_WoodinGHReadyPrograms
import UltimateL_WoodinGHReadyPairRank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2200000

set_predicate VpReadyFiberBit / vp_ready_fiber_bit_m (w R f g U p a F i) in M satisfies vp_ready_fiber_bit_read :=
  ⟪∃x∈R,∃r∈R,GhCodePair(w,f,g,x,a,r)∧rd_entry0_sat_l(p,r,U)∧rd_entry0_sat_l(x,i,F)⟫
theorem vp_ready_fiber_bit_delta {n} (w R f g U p a F i : Term n) :
    (vp_ready_fiber_bit_m w R f g U p a F i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (gh_ready_pair_delta ..)
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

/-- Every subset in the AMBIENT AD model of an arbitrary wellorderable
D already belongs to the actual rud Ready level, if a surjection
R→D and an ordinal-comparison norm on its fibers occur there.

This is the actual bounded Moschovakis coding lemma on a Ready level;
no claim that the level satisfies KP or contains the external AD
strategy. The strategy's real code is already in the level. -/
theorem vp_ready_all_fiber_subsets {w R A S U β D F η N C P : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I)
    (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su)
    (dU : M.mem D U) (fU : M.mem F U) (cU : M.mem C U)
    (fn : M.IsSetFunctionFromTo I F R D) (onto : M.IsSetSurjectiveOnto I F R D)
    (ord : M.IsOrdinal η) (nf : M.IsSetFunctionFromTo I N R η)
    (no : M.IsSetSurjectiveOnto I N R η)
    (same : ∀x y i j h k,Rd_entry_d x i F→Rd_entry_d y j F→
       Rd_entry_d x h N→Rd_entry_d y k N→(i=j↔h=k))
    (cmp : ∀x y,M.mem x R→M.mem y R→(Rd_entry_d x y C↔GhRankLt (M:=M) η N x y))
    (sub : M.MemberSubset P D) : M.mem P U := by
  have tr := ja_transitive_l S K₁ seed.transitive lev.2
  obtain ⟨rU,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed tr su ready
  obtain ⟨_,_,wU,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rU
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨G,gf,go,get⟩ := gh_ready_pair_norm Z real idx nf no
  obtain ⟨L,lU,lcmp⟩ := gh_ready_pair_comparison Z real idx lim seed.transitive lev rU cU cmp get
  obtain ⟨V,vU,cover⟩ := gh_ready_program_cover Z real ad seed tr su ready ord gf go lU lcmp
  obtain ⟨a,b,_,_,tags⟩ := gh_tags Z real
  let rf t (tr : M.mem t R) := fn0_of_function_l K ((real.2 t).mp tr)
  obtainₛ B,br := ⟪r∈R | ∃x∈R,∃y∈R,GhCodePair(w,f,g,x,y,r)∧∃i∈D,
    rd_entry0_sat_l(x,i,F)∧(i∈P↔GhEqual(y,a))⟫
  have hit j (je : M.mem j η) : ∃r,M.mem r R∧M.mem r B∧Rd_entry_d r j G := by
    obtain ⟨x,xr,xj⟩ := no j je
    obtain ⟨i,id,xi⟩ := fn.2.2 x xr
    have bit : ∃y,M.mem y R∧(M.mem i P↔y=a) := by
      by_cases ip : M.mem i P
      · exact ⟨a,tags.ar,iff_of_true ip rfl⟩
      · exact ⟨b,tags.br,iff_of_false ip tags.ab.symm⟩
    obtain ⟨y,yr,h⟩ := bit
    obtain ⟨r,xy⟩ := gh_codePair_exists Z real.1 idx (rf x xr) (rf y yr)
    have rr := (real.2 r).mpr (fn0_function_l K xy.1)
    exact ⟨r,rr,(br r).mpr ⟨rr,x,xr,y,yr,xy,i,id,xi,h⟩,(get r j rr).mpr ⟨x,xr,y,yr,xy,xj⟩⟩
  obtain ⟨p,pr,safe,meets⟩ := cover B hit
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ vp_ready_fiber_bit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ vp_ready_fiber_bit_delta .. }
  -- D is technically unused as formula parameter, since separation is on D.
  let ρ : Env M 8 := ⟨fun i=>[w,R,f,g,V,p,a,F].get i,fun _=>w⟩
  obtain ⟨P',pU,law⟩ := plain_jensen_limit_separation Z lim seed.transitive lev dU φ ρ
    (Fin.cases wU (Fin.cases rU (Fin.cases (tr R rU f ((real.2 f).mpr (fn0_function_l K idx.fst)))
      (Fin.cases (tr R rU g ((real.2 g).mpr (fn0_function_l K idx.snd))) (Fin.cases vU
      (Fin.cases (tr R rU p pr) (Fin.cases (tr R rU a tags.ar) (Fin.cases fU (fun i=>i.elim0)))))))))
  have sat i : M.mem i P'↔M.mem i D∧∃x,M.mem x R∧∃r,M.mem r R∧
      GhCodePair w f g x a r∧Rd_entry_d p r V∧Rd_entry_d x i F := by
    rw [law]
    simp only [schema_read,φ]
    rw [vp_ready_fiber_bit_read Z.1]
    rfl
  have eq : P'=P := Z.1.eq_of_same_members _ _ fun i=>by
    constructor
    · intro ip
      obtain ⟨_,x,xr,r,rr,xy,rp,xi⟩ := (sat i).mp ip
      obtain ⟨_,x',xr',y,yr,xy',j,_,xj,bit⟩ := (br r).mp (safe r rr rp)
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf x xr) (rf a tags.ar) (rf x' xr') (rf y yr) xy xy'
      exact (fn.1.2 _ _ _ xj xi) ▸ bit.mpr rfl
    · intro ip
      have id := sub i ip
      obtain ⟨x,xr,xi⟩ := onto i id
      obtain ⟨j,je,xj⟩ := nf.2.2 x xr
      obtain ⟨r,rr,rp,rj⟩ := meets j je
      obtain ⟨_,y,yr,b',br',yb,i',id',yi,bit⟩ := (br r).mp (safe r rr rp)
      obtain ⟨y',yr',b'',br'',yb',yj⟩ := (get r j rr).mp rj
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf y yr) (rf b' br') (rf y' yr') (rf b'' br'') yb yb'
      have ie := (same x y i i' j j xi yi xj yj).mpr rfl
      obtain rfl := ie
      obtain rfl := bit.mp ip
      exact (sat i).mpr ⟨id,y,yr,r,rr,yb,rp,yi⟩
  exact eq ▸ pU

#print axioms vp_ready_all_fiber_subsets
end UltimateL.RouteCol

