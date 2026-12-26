import ColumnReadyAllFiberSubsets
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

theorem vp_ready_fiber_universal {w R A S U β D F η N C : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I)
    (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su)
    (_dU : M.mem D U) (_fU : M.mem F U) (cU : M.mem C U)
    (fn : M.IsSetFunctionFromTo I F R D) (onto : M.IsSetSurjectiveOnto I F R D)
    (ord : M.IsOrdinal η) (nf : M.IsSetFunctionFromTo I N R η)
    (no : M.IsSetSurjectiveOnto I N R η)
    (same : ∀x y i j h k,Rd_entry_d x i F→Rd_entry_d y j F→
       Rd_entry_d x h N→Rd_entry_d y k N→(i=j↔h=k))
    (cmp : ∀x y,M.mem x R→M.mem y R→(Rd_entry_d x y C↔GhRankLt (M:=M) η N x y)) :
    ∃f g V a,M.mem f U∧M.mem g U∧M.mem V U∧M.mem a R∧Kc_index_d I w f g∧
      ∀P,M.MemberSubset P D→∃p,M.mem p R∧∀i,M.mem i D→
        (M.mem i P↔VpReadyFiberBit w R f g V p a F i) := by
  have tr := ja_transitive_l S K₁ seed.transitive lev.2
  obtain ⟨rU,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed tr su ready
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨G,gf,go,get⟩ := gh_ready_pair_norm Z real idx nf no
  obtain ⟨L,lU,lcmp⟩ := gh_ready_pair_comparison Z real idx lim seed.transitive lev rU cU cmp get
  obtain ⟨V,vU,cover⟩ := gh_ready_program_cover Z real ad seed tr su ready ord gf go lU lcmp
  obtain ⟨a,b,_,_,tags⟩ := gh_tags Z real
  let rf t (tr : M.mem t R) := fn0_of_function_l K ((real.2 t).mp tr)
  refine ⟨f,g,V,a,tr R rU f ((real.2 f).mpr (fn0_function_l K idx.fst)),
    tr R rU g ((real.2 g).mpr (fn0_function_l K idx.snd)),vU,tags.ar,idx,?_⟩
  intro P sub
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
  refine ⟨p,pr,fun i id=>?_⟩
  constructor
  · intro ip
    obtain ⟨x,xr,xi⟩ := onto i id
    obtain ⟨j,je,xj⟩ := nf.2.2 x xr
    obtain ⟨r,rr,rp,rj⟩ := meets j je
    obtain ⟨_,y,yr,b',br',yb,i',id',yi,bit⟩ := (br r).mp (safe r rr rp)
    obtain ⟨y',yr',b'',br'',yb',yj⟩ := (get r j rr).mp rj
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf y yr) (rf b' br') (rf y' yr') (rf b'' br'') yb yb'
    have ie := (same x y i i' j j xi yi xj yj).mpr rfl
    obtain rfl := ie
    obtain rfl := bit.mp ip
    exact ⟨y,yr,r,rr,yb,rp,yi⟩
  · rintro ⟨x,xr,r,rr,xy,rp,xi⟩
    obtain ⟨_,x',xr',y,yr,xy',j,_,xj,bit⟩ := (br r).mp (safe r rr rp)
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf x xr) (rf a tags.ar) (rf x' xr') (rf y yr) xy xy'
    exact (fn.1.2 _ _ _ xj xi) ▸ bit.mpr rfl

#print axioms vp_ready_fiber_universal
end UltimateL.RouteCol

