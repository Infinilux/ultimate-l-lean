import RouteAResponseCells
import UltimateL_WoodinGHLocalMarkedChart
import UltimateL_WoodinGHLocalFixedHighCof
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KI" => ZF.models_kpi_l Z

private theorem pair_left_in {D p a b : M.Domain} (tr : M.TransitiveSet D) (pd : M.mem p D)
    (pp : KPair_d M p a b) : M.mem a D := by
  obtain ⟨s,t,hs,_,hp⟩ := pp
  exact tr s (tr p pd s ((hp s).mpr (.inl rfl))) a ((hs a).mpr rfl)

/- Actual moving chart plus native Ready and the same root, without any
initial chart, response oracle, Tarski hypothesis or elementarity assumption. -/
set_option maxHeartbeats 2600000 in
theorem realized_moving_zero {w R f g x A S U β b : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w)
    (ar : M.MemberSubset A R) (seed : UltimateL.Intro.Seed (M:=M) A R S)
    (sU : M.mem S U) (ready : GhReadyAt S U sU)
    (root : GhNativeRootDecoder U x decode) (xr : M.mem x R) (lev : Ja_d S β U)
    (bf : M.IsSetFunctionFromTo J b w β)
    (cof : ∀ a,M.mem a β → ∃ i c,M.mem i w ∧ Rd_entry_d i c b ∧ M.mem a c) :
    ∃ e Q F₀ H T π, (∀ k,¬M.mem k e) ∧ M.mem e w ∧ M.IsSetFunctionFromTo J Q w U ∧ Rd_entry_d e F₀ Q ∧
      GhLiteralAnchors (M:=M) w R f g F₀ ∧
      (∀ i F,Rd_entry_d i F Q → M.IsSetFunctionFromTo J F R U) ∧
      (∀ y,M.mem y H ↔ ∃ i,M.mem i w ∧ AtG R Q i y) ∧
      M.TransitiveSet T ∧ Mc_iso_d H T π ∧ (∀ y,M.mem y R → Rd_entry_d y y π) ∧
      (∃ st : M.mem S T,GhReadyAt S T st) ∧ GhNativeRootDecoder T x decode := by
  let tr := seed.transitive
  let ut := ja_transitive_l S KI tr lev.2
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z lev ut sU ready
  have wb := gh_native_ready_above_omega Z real seed lev ut sU ready
  have cross := limit_cross_values_of_native Z lim.1 ut sU (fun i h=>((ord i).mp h).1) ready.2.1
  have rS : M.mem R S := by
    obtain ⟨p,pa,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pa R).mpr (.inr rfl))
  have rU := ut S sU R rS
  have wU := ((ord w).mp wb).1
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have wsub : M.MemberSubset w S := by
    intro i iw
    obtain ⟨v,_,p,pp,pf⟩ := idx.fst.2.1 i iw
    exact pair_left_in tr (tr f (tr R rS f fr) p pf) pp
  obtain ⟨Fₛ,fsU,fs,onto⟩ := gh_local_seed_surj Z real idx lim lev sU ar seed
  obtain ⟨F₀,fU,ff,fo,mark⟩ := gh_local_marked_surjection Z real idx lim tr lev rU sU fsU (tr R rS) fs onto
  obtain ⟨Cs,cs,cell,occ,cover⟩ := occupied_cofinal_cells Z rS lim lev tr (real.1.isLimitOrdinal K) wb ord cross bf cof
  obtain ⟨z,empty,zw⟩ := real.1.1.1
  obtain ⟨o,os,ow⟩ := real.1.1.2 z zw
  obtain ⟨k,ks,kw⟩ := real.1.1.2 o ow
  obtain ⟨l,ls,lw⟩ := real.1.1.2 k kw
  have zo : z≠o := fun h=>empty z (h.symm ▸ os.predecessor_mem)
  have kz : k≠z := fun h=>empty o (h ▸ ks.predecessor_mem)
  have ko : k≠o := fun h=>KP.mem_irrefl_d K o (h ▸ ks.predecessor_mem)
  have lz : l≠z := fun h=>empty k (h ▸ ls.predecessor_mem)
  have lo : l≠o := fun h=>KP.mem_irrefl_d K o (((real.1.isOrdinal K).mem lw).transitive k ls.predecessor_mem o ks.predecessor_mem |> fun t => h ▸ t)
  have lk : l≠k := fun h=>KP.mem_irrefl_d K k (h ▸ ls.predecessor_mem)
  obtain ⟨Ops,ofn,scope,sep,readyMenu,rootMenu⟩ :=
    make_real_menu Z real.1 zw ow zo.symm idx dc cs (by
      intro q _ i _ C ic
      obtain ⟨ct,cr,j,B,_,ju,jp,bu,jB,_,cb⟩ := cell i C ic
      let nc : Nonempty {y // M.mem y C} := ⟨⟨R,occ i C ic⟩⟩
      exact ⟨nc,ct,cr,occupied_response Z real idx lim tr lev sU ready rU
        (cs.output_mem_of_pairMember ic) (occ i C ic) ct bu ju jp jB cb fsU fs onto q.2 nc⟩)
  obtain ⟨L,inside,decoder⟩ := actual_fixed_root Z lim tr lev real.1 wU root
  obtain ⟨D,df,has,constants⟩ := finite_names Z real.1 zw ow zo.symm idx cs (S::w::L) (by
    simp only [List.forall_mem_cons];exact ⟨sU,wU,inside⟩)
  have fwide : M.IsSetFunctionFromTo J F₀ R U := ⟨ff.1,ff.2.1,fun a ha=>by
    obtain ⟨y,ys,ay⟩ := ff.2.2 a ha; exact ⟨y,ut S sU y ys,ay⟩⟩
  obtain ⟨Q,qf,zero,typed,next⟩ := dc_chart_sequence Z lim tr lev (real.1.isLimitOrdinal K) wb cross real idx dc
    empty (ut w wU z zw) (ut w wU o ow) (ut w wU k kw) lw kw ow zw zo kz ko lz lo lk
    wU rU (ut R rU f fr) (ut R rU g gr) ofn df (fun i _ G ig => scope i G ig) fU fwide x xr
  obtain ⟨H,names,pairs,apps,hit⟩ := run_hull Z real.1 qf ofn df typed next
  have hu : M.MemberSubset H U := by
    intro y yh;obtain ⟨i,_,F,iF,_,_,ay⟩ := (names y).mp yh
    exact (typed i F iF).output_mem_of_pairMember ay
  have namedD y (h : Hit D y) : M.mem y H := h.elim fun i hi=>hit i y hi
  have sH := namedD S (constants S (by simp))
  have wH := namedD w (constants w (by simp))
  have all : M.MemberSubset S H := fun y ys=>by
    obtain ⟨a,ar',ay⟩ := fo y ys;exact (names y).mpr ⟨z,zw,F₀,zero,a,ar',ay⟩
  have cells i C (ic : Rd_entry_d i C Cs) := And.intro (cell i C ic).1 (cell i C ic).2.1
  obtain ⟨T,π,tt,iso,points⟩ := actual_moving_collapse Z hu pairs apps cover cells sep
  let sys : System Z U H T π Cs w Ops R S :=
    ⟨hu,sH,tt,iso,cs,fun i C ic=>namedD C (has C ⟨i,ic⟩),cells,cover,pairs,apps⟩
  have fix y (ys : M.mem y S) : Rd_entry_d y y π := by
    obtain ⟨v,_,yv⟩ := (iso.bijection_l K).1.1.2.2 y (all y ys)
    exact (mc_fixed_transitive_l KI tr all ys ((points y v).mp yv).2).symm ▸ yv
  have fixSub y (yh : M.mem y H) (sub : M.MemberSubset y S) : Rd_entry_d y y π := by
    obtain ⟨v,_,yv⟩ := (iso.bijection_l K).1.1.2.2 y yh
    exact (mc_fixed_subset_l KI tr all sub ((points y v).mp yv).2).symm ▸ yv
  have sfix := fixSub S sH (fun _=>id)
  have wfix := fixSub w wH wsub
  have xfix := fix x (tr R rS x xr)
  exact ⟨z,Q,F₀,H,T,π,empty,zw,qf,zero,mark,typed,names,tt,iso,(fun y yr=>fix y (tr R rS y yr)),
    ⟨_,ready_under_collapse Z sys ut readyMenu real rS sfix wfix (fix R rS) ready⟩,
    decoder sys rootMenu (fun y hy=>namedD y (constants y (by simp [hy]))) wfix xfix⟩
#print axioms realized_moving_zero
end UltimateL.RouteA
