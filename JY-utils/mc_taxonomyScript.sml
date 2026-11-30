(* Scratch work of Jared Yeager, for use in work with Eric Hall and Michael Norrish *)

open HolKernel Parse boolLib bossLib;
open dep_rewrite;
open pairTheory;
open arithmeticTheory;
open pred_setTheory;
open listTheory;
open rich_listTheory;
open realTheory;
open realLib;
open extrealTheory;
open sigma_algebraTheory;
open borelTheory;
open measureTheory;
open lebesgueTheory;
open martingaleTheory;
open probabilityTheory;

(* open ex_machina; *)
open trivialTheory;
open pispaceTheory;
open memoryless_channelTheory;

val _ = new_theory "mc_taxonomy";

val _ = hide "W";

(* More TODOs
maybe memoryless_channel_wf_sigma_algebra_property should probably be
    wf_memoryless_channel_sigma_algebra_property
maybe mcdomain0 (_,_,_) should be a [simp]
basic_fusion_channel_rep consistent variable ordering
*)

(* ---------------------------------------------------------------------------*)
(* Lemmas to port to Trivial                                                  *)
(* ---------------------------------------------------------------------------*)

(* Proof by Claude *)
Theorem FINITE_general_cross:
    ∀cons A B. FINITE A ∧ FINITE B ⇒ FINITE (general_cross cons A B)
Proof
    rpt strip_tac >>
    ‘general_cross cons A B = IMAGE (UNCURRY cons) (A × B)’ by (
        simp[Once EXTENSION,IN_general_cross,EXISTS_PROD] >> metis_tac[]) >>
    pop_assum SUBST1_TAC >> simp[FINITE_CROSS]
QED

Theorem COUNTABLE_PRODUCT:
    ∀f s t. countable s ∧ countable t ⇒ countable {f x y | x ∈ s ∧ y ∈ t}
Proof
    rw[] >> qspecl_then [‘f’,‘s’,‘K t’] mp_tac cardinalTheory.COUNTABLE_PRODUCT_DEPENDENT >>
    simp[]
QED

(* --------------- Generating Lists ------------------------------------------*)

Definition GEN_LIST_SET_DEF:
    GEN_LIST_SET n s = {l | LENGTH l = n ∧ ∀i. i < n ⇒ EL i l ∈ s}
End

(*
val _ = reveal "C";
Definition GEN_LIST_SET_DEF:
    GEN_LIST_SET s n = {l | LENGTH l = n ∧ C EL l ∈ ((count n) → s)}
End
*)

(* Proof by Claude *)
Theorem GEN_LIST_SET_1:
    ∀s. GEN_LIST_SET 1 s = IMAGE (λx. [x]) s
Proof
    simp[GEN_LIST_SET_DEF,EXTENSION] >> Cases_on ‘x’ >> simp[] >> Cases_on ‘t’ >> simp[]
QED

(* Proof by Claude *)
Theorem general_cross_APPEND_GEN_LIST_SET:
    ∀m n s. general_cross $++ (GEN_LIST_SET m s) (GEN_LIST_SET n s) = GEN_LIST_SET (m + n) s
Proof
    rw[Once EXTENSION,IN_general_cross,GEN_LIST_SET_DEF] >> eq_tac >> rw[]
    >- simp[]
    >- (rw[EL_APPEND_EQN] >> first_x_assum irule >> simp[])
    >- (qexistsl [‘TAKE m x’,‘DROP m x’] >> simp[EL_TAKE,EL_DROP])
QED

(* Proof by Claude *)
Theorem TAKE_DROP_GEN_LIST_SET:
    ∀m n s l. l ∈ GEN_LIST_SET (m + n) s ⇒
        TAKE m l ∈ GEN_LIST_SET m s ∧ DROP m l ∈ GEN_LIST_SET n s
Proof
    rw[GEN_LIST_SET_DEF,EL_TAKE,EL_DROP]
QED

(* Proof by Claude *)
Theorem FINITE_GEN_LIST_SET:
    ∀n s. FINITE s ⇒ FINITE (GEN_LIST_SET n s)
Proof
    rpt strip_tac >> Induct_on ‘n’
    >- (‘GEN_LIST_SET 0 s = {[]}’ by simp[GEN_LIST_SET_DEF,EXTENSION] >> simp[]) >>
    ‘GEN_LIST_SET (SUC n) s = general_cross $++ (GEN_LIST_SET 1 s) (GEN_LIST_SET n s)’ by
        simp[general_cross_APPEND_GEN_LIST_SET,ADD1] >>
    simp[FINITE_general_cross,GEN_LIST_SET_1]
QED

(* --------------- General Arithmetic ----------------------------------------*)

(* Extreal sum helpers for non-negative terms, where the library versions     *)
(* need finite (Normal) constants.                                            *)

(* Theorem and proof by Claude, reworked *)
Theorem EXTREAL_SUM_IMAGE_CMUL_POS:
    ∀s. FINITE s ⇒ ∀f c. 0x ≤ c ∧ (∀x. x ∈ s ⇒ 0 ≤ f x) ⇒
        ∑ (λx. c * f x) s = c * ∑ f s
Proof
    ho_match_mp_tac FINITE_INDUCT >> rw[EXTREAL_SUM_IMAGE_EMPTY,mul_lzero] >>
    (* Peel e off a sum of non-negative terms. *)
    ‘∀g. (∀x. x ∈ e INSERT s ⇒ 0 ≤ g x) ⇒ ∑ g (e INSERT s) = g e + ∑ g s’ by (
        rw[] >> DEP_PURE_ONCE_REWRITE_TAC[EXTREAL_SUM_IMAGE_PROPERTY] >>
        simp[DELETE_NON_ELEMENT_RWT] >> disj1_tac >> rw[] >>
        irule pos_not_neginf >> gs[]) >>
    ‘∑ f (e INSERT s) = f e + ∑ f s’ by (first_assum irule >> metis_tac[IN_INSERT]) >>
    ‘∑ (λx. c * f x) (e INSERT s) = c * f e + ∑ (λx. c * f x) s’ by (
        first_assum (qspec_then ‘λx. c * f x’ mp_tac) >> simp[] >>
        disch_then irule >> rw[] >> irule le_mul >> metis_tac[IN_INSERT]) >>
    ‘∑ (λx. c * f x) s = c * ∑ f s’ by (first_x_assum irule >> metis_tac[IN_INSERT]) >>
    simp[] >> irule (GSYM add_ldistrib) >> disj1_tac >> gs[] >>
    irule EXTREAL_SUM_IMAGE_POS >> gs[]
QED

(* Theorem by Claude, proof totally redone *)
Theorem NESTED_EXTREAL_SUM_IMAGE_REVERSE_POS:
    ∀(f :α -> β -> extreal) A B. FINITE A ∧ FINITE B ∧ (∀x y. x ∈ A ∧ y ∈ B ⇒ 0 ≤ f x y) ⇒
        ∑ (λx. ∑ (f x) B) A = ∑ (λy. ∑ (λx. f x y) A) B
Proof
    rw[] >> irule NESTED_EXTREAL_SUM_IMAGE_REVERSE >>
    rw[] >> first_x_assum dxrule_all >>
    Cases_on ‘f x y’ >> simp[]
QED

(* Theorem and proof by Claude *)
Theorem EXTREAL_PROD_IMAGE_COUNT_ADD:
    ∀(f :num -> extreal) m n.
        EXTREAL_PROD_IMAGE f (count (m + n)) =
        EXTREAL_PROD_IMAGE f (count m) * EXTREAL_PROD_IMAGE (λi. f (i + m)) (count n)
Proof
    rw[count_add] >>
    DEP_PURE_ONCE_REWRITE_TAC[EXTREAL_PROD_IMAGE_DISJOINT_UNION] >>
    simp[DISJOINT_DEF,Once EXTENSION] >>
    DEP_PURE_ONCE_REWRITE_TAC[EXTREAL_PROD_IMAGE_IMAGE] >>
    simp[INJ_DEF,combinTheory.o_DEF] >>
    AP_TERM_TAC >> irule EXTREAL_PROD_IMAGE_EQ >> simp[]
QED

(* --------------- Results in Finite Case ------------------------------------*)

Definition discrete_msp_def:
    discrete_msp m ⇔ FINITE (m_space m) ∧ measurable_sets m = POW (m_space m)
End

Definition discrete_measure_space_def:
    discrete_measure_space m ⇔ measure_space m ∧ discrete_msp m
End

Definition discrete_prob_space_def:
    discrete_prob_space p ⇔ prob_space p ∧ discrete_msp p
End

Theorem discrete_prob_space_alt:
    ∀p. discrete_prob_space p ⇔ discrete_measure_space p ∧ measure p (m_space p) = 1
Proof
    simp[discrete_prob_space_def,prob_space_def,discrete_measure_space_def] >> metis_tac[]
QED

Theorem discrete_measure_space_FINITE_mspace:
    ∀m. discrete_measure_space m ⇒ FINITE (m_space m)
Proof
    simp[discrete_measure_space_def,discrete_msp_def]
QED

(* TODO: shortcut/definition/overload for measure m {x}? *)
Theorem discrete_measure_space_measure_sum:
    ∀m s. discrete_measure_space m ∧ s ∈ measurable_sets m ⇒
        measure m s = ∑ (λx. measure m {x}) s
Proof
    rw[discrete_measure_space_def,discrete_msp_def] >>
    irule MEASURE_EXTREAL_SUM_IMAGE >> simp[IN_POW] >>
    irule_at Any SUBSET_FINITE >> first_assum $ irule_at Any >>
    drule_all MEASURE_SPACE_SUBSET_MSPACE >> simp[SUBSET_DEF]
QED

(* Proof by Claude *)
Theorem discrete_measure_space_pos_fn_integral_sum:
    ∀m f. discrete_measure_space m ∧ (∀x. x ∈ m_space m ⇒ 0 ≤ f x) ⇒
        ∫⁺ m f = ∑ (λx. f x * measure m {x}) (m_space m)
Proof
    rw[discrete_measure_space_def,discrete_msp_def] >>
    (* Singletons of points of the (POW) space are measurable. *)
    ‘∀x. x ∈ m_space m ⇒ {x} ∈ measurable_sets m’ by (
        rw[] >> ‘{x} ∈ POW (m_space m)’ suffices_by metis_tac[] >>
        simp[IN_POW,SUBSET_DEF]) >>
    ‘sigma_algebra (measurable_space m)’ by metis_tac[MEASURE_SPACE_SIGMA_ALGEBRA] >>
    (* Pointwise, f is the finite sum of its atoms' contributions:            *)
    (* ∑_x f(x)·𝟙_{x}(t) = f(t), since only the x = t term survives.          *)
    ‘∀t. t ∈ m_space m ⇒
        ∑ (λx. f x * indicator_fn {x} t) (m_space m) = f t’ by (
        rpt strip_tac >>
        ‘m_space m = t INSERT (m_space m DELETE t)’ by metis_tac[INSERT_DELETE] >>
        pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
        DEP_PURE_ONCE_REWRITE_TAC[EXTREAL_SUM_IMAGE_PROPERTY] >>
        conj_tac
        >- (conj_tac >- simp[] >>
            disj1_tac >> rw[] >> irule pos_not_neginf >> irule le_mul >>
            simp[INDICATOR_FN_POS] >> gs[IN_INSERT, IN_DELETE] >> gs[]) >>
        simp[DELETE_DELETE] >>
        ‘∑ (λx. f x * indicator_fn {x} t) (m_space m DELETE t) = 0’ by (
            irule EXTREAL_SUM_IMAGE_0 >> simp[] >> rw[] >>
            ‘indicator_fn {x} t = 0’ by (rw[indicator_fn_def] >> gs[IN_DELETE]) >>
            simp[]) >>
        simp[indicator_fn_def]) >>
    (* Step 1: replace f by its atomic decomposition under the integral.      *)
    ‘∫⁺ m f = ∫⁺ m (λt. ∑ (λx. f x * indicator_fn {x} t) (m_space m))’ by (
        irule pos_fn_integral_cong >> rpt conj_tac
        >- (rw[] >> irule EXTREAL_SUM_IMAGE_POS >> rw[] >> irule le_mul >>
            simp[INDICATOR_FN_POS] >> gs[])
        >- simp[] >- (rw[] >> metis_tac[]) >- simp[]) >>
    pop_assum SUBST1_TAC >>
    (* Step 2: push the integral through the finite sum (linearity for        *)
    (* non-negative functions; needs no finiteness of f).                     *)
    ‘∫⁺ m (λt. ∑ (λx. f x * indicator_fn {x} t) (m_space m)) =
     ∑ (λx. ∫⁺ m (λt. f x * indicator_fn {x} t)) (m_space m)’ by (
        ho_match_mp_tac pos_fn_integral_sum >> rpt conj_tac
        >- gs[] >- gs[]
        >- (rw[] >> irule le_mul >> simp[INDICATOR_FN_POS] >> gs[])
        >- (rw[] >> ho_match_mp_tac IN_MEASURABLE_BOREL_MUL_INDICATOR >>
            gs[subsets_def] >> irule_at Any IN_MEASURABLE_BOREL_CONST' >>
            simp[POW_SIGMA_ALGEBRA])) >>
    pop_assum SUBST1_TAC >>
    (* Step 3: each atom's integral collapses to f x · measure {x} (extreal   *)
    (* coefficient, so the PosInf case is handled uniformly).                 *)
    irule EXTREAL_SUM_IMAGE_EQ >> rpt conj_tac
    >- (rw[] >> irule pos_fn_integral_cmul_indicator' >> gs[])
    >- gs[]
    >- (disj1_tac >> rw[]
        >- (irule pos_not_neginf >> irule pos_fn_integral_pos >> rw[] >>
            irule le_mul >> simp[INDICATOR_FN_POS] >> gs[])
        >- (irule pos_not_neginf >> irule le_mul >> gs[MEASURE_POSITIVE]))
QED

(* Product measures of finite spaces with POW sigma-algebras.                 *)
(* Generic in the pairing operation cons; channels use cons = $++.            *)

(* Theorem and proof by Claude, both reworked *)
Theorem discrete_measure_space_measure_singleton_pos:
    ∀m x. discrete_measure_space m ∧ x ∈ m_space m ⇒ 0 ≤ measure m {x}
Proof
    rw[] >> irule MEASURE_POSITIVE >>
    gs[discrete_measure_space_def,discrete_msp_def] >> simp[IN_POW]
QED

(* Theorem and proof by Claude, both reworked *)
Theorem general_sigma_POW_countable:
    ∀cons A B. countable A ∧ countable B ⇒
        general_sigma cons (A,POW A) (B,POW B) =
            (general_cross cons A B,POW (general_cross cons A B))
Proof
    rw[general_sigma_def,sigma_def] >> irule SUBSET_ANTISYM >> conj_tac
    >- (irule BIGINTER_SUBSET >> irule_at Any SUBSET_REFL >> simp[POW_SIGMA_ALGEBRA] >>
        simp[Once SUBSET_DEF,general_prod_def,PULL_EXISTS] >> rw[IN_POW] >>
        simp[Once SUBSET_DEF,general_cross_def,PULL_EXISTS] >> rw[] >>
        irule_at Any EQ_REFL >> gs[SUBSET_DEF]) >>
    rw[SUBSET_DEF] >> rename [‘s ∈ P’] >>
    ‘s = BIGUNION (IMAGE (λe. {e}) s)’ by simp[EXTENSION,IN_BIGUNION_IMAGE] >>
    pop_assum SUBST1_TAC >> dxrule $ iffLR sigma_algebra_def >> simp[subsets_def] >>
    disch_then $ irule o (cj 2) >> irule_at Any image_countable >> conj_tac
    >- (gs[IN_POW] >> dxrule_at_then (Pos $ el 2) irule subset_countable >>
        simp[general_cross_def] >> irule COUNTABLE_PRODUCT >> simp[]) >>
    simp[SUBSET_DEF,PULL_EXISTS] >> qx_gen_tac ‘e’ >> strip_tac >>
    gs[IN_POW,SUBSET_DEF] >> first_x_assum dxrule >>
    simp[general_cross_def,PULL_EXISTS] >> rw[] >> first_x_assum irule >>
    simp[general_prod_def] >> qexistsl [‘{a}’,‘{b}’] >>
    simp[general_cross_def,IN_POW,EXTENSION]
QED

Theorem general_sigma_POW_FINITE:
    ∀cons A B. FINITE A ∧ FINITE B ⇒
        general_sigma cons (A,POW A) (B,POW B) =
            (general_cross cons A B,POW (general_cross cons A B))
Proof
    simp[finite_countable,general_sigma_POW_countable]
QED

(* The product measure of s is the total weight of the pairs landing in s.   *)
(* Theorem and proof by Claude, both reworked *)
Theorem discrete_measure_space_general_prod_measure_sum:
    ∀cons m0 m1 s. discrete_measure_space m0 ∧ discrete_measure_space m1 ⇒
        general_prod_measure cons m0 m1 s =
            ∑ (λ(x,y). measure m0 {x} * measure m1 {y})
                {(x,y) | x ∈ m_space m0 ∧ y ∈ m_space m1 ∧ cons x y ∈ s}
Proof
    rpt strip_tac >>
    imp_res_tac discrete_measure_space_FINITE_mspace >>
    imp_res_tac discrete_measure_space_measure_singleton_pos >>
    ‘∀x y. x ∈ m_space m0 ∧ y ∈ m_space m1 ⇒ 0 ≤ 𝟙 s (cons x y) * measure m0 {x} * measure m1 {y}’ by
        metis_tac[le_mul,INDICATOR_FN_POS] >>
    (* Both integrals collapse to sums over the atoms (y outer, x inner).     *)
    ‘∀y. ∫⁺ m0 (λx. 𝟙 s (cons x y)) = ∑ (λx. 𝟙 s (cons x y) * measure m0 {x}) (m_space m0)’ by (rw[] >>
        qspecl_then [‘m0’,‘λx. 𝟙 s (cons x y)’] mp_tac discrete_measure_space_pos_fn_integral_sum >>
        simp[INDICATOR_FN_POS]) >>
    ‘general_prod_measure cons m0 m1 s =
     ∑ (λy. ∑ (λx. 𝟙 s (cons x y) * measure m0 {x}) (m_space m0) * measure m1 {y}) (m_space m1)’ by (
        simp[general_prod_measure_def] >>
        qspecl_then [‘m1’,‘λy. ∑ (λx. 𝟙 s (cons x y) * measure m0 {x}) (m_space m0)’] mp_tac
            discrete_measure_space_pos_fn_integral_sum >>
        simp[] >> disch_then irule >>
        rw[] >> irule EXTREAL_SUM_IMAGE_POS >>
        simp[le_mul,INDICATOR_FN_POS]) >>
    pop_assum SUBST1_TAC >> pop_assum kall_tac >>
    (* Push v {y} into the inner sum, swap the order of summation, and        *)
    (* flatten into one sum over A × B.                                       *)
    ‘∑ (λy. ∑ (λx. 𝟙 s (cons x y) * measure m0 {x}) (m_space m0) * measure m1 {y}) (m_space m1) =
     ∑ (λy. ∑ (λx. 𝟙 s (cons x y) * measure m0 {x} * measure m1 {y}) (m_space m0)) (m_space m1)’ by (
        irule EXTREAL_SUM_IMAGE_EQ' >> rw[] >>
        qmatch_goalsub_abbrev_tac ‘∑ f A’ >> simp[] >>
        irule $ SRULE [Once mul_comm] $ GSYM $ SRULE [Once mul_comm] EXTREAL_SUM_IMAGE_CMUL_POS >>
        simp[Abbr ‘f’,le_mul,INDICATOR_FN_POS]) >>
    pop_assum SUBST1_TAC >>
    simp[Once NESTED_EXTREAL_SUM_IMAGE_REVERSE_POS] >>
    simp[pos_not_neginf,EXTREAL_SUM_IMAGE_SUM_IMAGE] >> (* simp[LAMBDA_PROD] >> *)
    (* Drop the pairs missing s (indicator 0); on the rest the indicator is 1. *)
    ‘{(x,y) | x ∈ m_space m0 ∧ y ∈ m_space m1 ∧ cons x y ∈ s} =
     (m_space m0 × m_space m1) ∩ {p | cons (FST p) (SND p) ∈ s}’ by
        simp[EXTENSION,FORALL_PROD,CONJ_ASSOC] >>
    pop_assum SUBST1_TAC >>
    ‘∑ (λx. 𝟙 s (cons (FST x) (SND x)) * measure m0 {FST x} * measure m1 {SND x})
      (m_space m0 × m_space m1) =
     ∑ (λx. 𝟙 s (cons (FST x) (SND x)) * measure m0 {FST x} * measure m1 {SND x})
      ((m_space m0 × m_space m1) ∩ {p | cons (FST p) (SND p) ∈ s})’ by (
        irule (GSYM EXTREAL_SUM_IMAGE_INTER_ELIM) >> simp[] >> conj_tac
        >- simp[indicator_fn_def] >>
        disj1_tac >> rw[] >> irule pos_not_neginf >> gs[]) >>
    pop_assum SUBST1_TAC >>
    irule EXTREAL_SUM_IMAGE_EQ' >>
    simp[FORALL_PROD,indicator_fn_def,INTER_FINITE,FINITE_CROSS]
QED

Theorem discrete_measure_space_in_general_prod_measurable_sets:
    ∀cons m0 m1 s. discrete_measure_space m0 ∧ discrete_measure_space m1 ⇒
        (s ∈ measurable_sets (general_prod_measure_space cons m0 m1) ⇔
        s ⊆ general_cross cons (m_space m0) (m_space m1))
Proof
    rw[general_prod_measure_space_def,discrete_measure_space_def,discrete_msp_def] >>
    simp[general_sigma_POW_FINITE,IN_POW]
QED

(* When cons can be undone on A × B, the sum can range over s itself.        *)
(* Theorem and proof by Claude, both reworked *)
Theorem discrete_measure_space_general_prod_measure_split_sum:
    ∀cons car cdr m0 m1 s. discrete_measure_space m0 ∧ discrete_measure_space m1 ∧
        (∀x y. x ∈ m_space m0 ∧ y ∈ m_space m1 ⇒
            car (cons x y) = x ∧ cdr (cons x y) = y) ∧
        s ∈ measurable_sets (general_prod_measure_space cons m0 m1) ⇒
        general_prod_measure cons m0 m1 s = ∑ (λz. measure m0 {car z} * measure m1 {cdr z}) s
Proof
    csimp[discrete_measure_space_in_general_prod_measurable_sets] >> rw[] >>
    imp_res_tac discrete_measure_space_FINITE_mspace >>
    imp_res_tac discrete_measure_space_measure_singleton_pos >>
    simp[discrete_measure_space_general_prod_measure_sum] >>
    (* s is the image of the index set under cons, injective by car/cdr.      *)
    qabbrev_tac ‘P = {(x,y) | x ∈ m_space m0 ∧ y ∈ m_space m1 ∧ cons x y ∈ s}’ >>
    ‘FINITE P’ by (
        irule SUBSET_FINITE >> qexists_tac ‘m_space m0 × m_space m1’ >>
        simp[FINITE_CROSS,Abbr ‘P’,SUBSET_DEF,FORALL_PROD]) >>
    ‘s = IMAGE (λp. cons (FST p) (SND p)) P’ by (
        simp[Abbr ‘P’,EXTENSION,EXISTS_PROD] >>
        gs[SUBSET_DEF,general_cross_def] >> metis_tac[]) >>
    pop_assum SUBST1_TAC >>
    DEP_PURE_ONCE_REWRITE_TAC[EXTREAL_SUM_IMAGE_IMAGE] >> rpt conj_tac
    >- simp[]
    >- (simp[INJ_DEF,Abbr ‘P’,FORALL_PROD,EXISTS_PROD] >> metis_tac[])
    >- (disj1_tac >> simp[Abbr ‘P’,PULL_EXISTS] >> rw[] >>
        irule pos_not_neginf >> irule le_mul >> simp[]) >>
    irule EXTREAL_SUM_IMAGE_EQ' >> simp[Abbr ‘P’,FORALL_PROD,combinTheory.o_DEF]
QED

(* Theorem and proof by Claude, tweaked *)
Theorem discrete_measure_space_general_prod_measure_APPEND_sum:
    ∀n m0 m1 s. discrete_measure_space m0 ∧ discrete_measure_space m1 ∧
        (∀x. x ∈ m_space m0 ⇒ LENGTH x = n) ∧
        s ∈ measurable_sets (general_prod_measure_space $++ m0 m1) ⇒
        general_prod_measure $++ m0 m1 s =
            ∑ (λz. measure m0 {TAKE n z} * measure m1 {DROP n z}) s
Proof
    rpt strip_tac >>
    irule discrete_measure_space_general_prod_measure_split_sum >> simp[] >>
    rw[] >> res_tac >> gvs[TAKE_APPEND1,DROP_APPEND1]
QED

(* No injectivity needed: the product measure is the image of u ⊗ v under    *)
(* cons, and finite additivity suffices on a finite space.                    *)
(* Theorem and proof by Claude, tweaked *)
Theorem discrete_measure_space_general_prod_measure_space:
    ∀cons m0 m1 s. discrete_measure_space m0 ∧ discrete_measure_space m1 ⇒
        discrete_measure_space (general_prod_measure_space cons m0 m1)
Proof
    rw[] >> reverse $ rw[discrete_measure_space_def,discrete_msp_def]
    >- (simp[EXTENSION,discrete_measure_space_in_general_prod_measurable_sets,IN_POW] >>
        simp[general_prod_measure_space_def])
    >- (imp_res_tac discrete_measure_space_FINITE_mspace >>
        simp[general_prod_measure_space_def,FINITE_general_cross]) >>
    imp_res_tac $ cj 2 $ iffLR discrete_measure_space_def >> gs[discrete_msp_def] >>
    imp_res_tac discrete_measure_space_measure_singleton_pos >>
    simp[general_prod_measure_space,general_sigma_POW_FINITE] >>
    irule finite_additivity_sufficient_for_finite_spaces2 >>
    simp[POW_SIGMA_ALGEBRA,FINITE_general_cross,positive_def,additive_def] >>
    simp[discrete_measure_space_general_prod_measure_sum] >>
    (* The measure of s is a sum of non-negative terms over the pairs that   *)
    (* cons into s, so it is non-negative and adds over disjoint s and t.    *)
    qabbrev_tac ‘f = λ(x,y). measure m0 {x} * measure m1 {y}’ >>
    ‘∀x y. x ∈ m_space m0 ∧ y ∈ m_space m1 ⇒ 0 ≤ f (x,y)’ by (
        rw[Abbr ‘f’] >> irule le_mul >> simp[]) >>
    ‘∀s. FINITE {(x,y) | x ∈ m_space m0 ∧ y ∈ m_space m1 ∧ cons x y ∈ s}’ by (
        rw[] >> irule SUBSET_FINITE >> qexists_tac ‘m_space m0 × m_space m1’ >>
        simp[FINITE_CROSS,SUBSET_DEF,FORALL_PROD]) >>
    reverse conj_tac >> rpt strip_tac
    >- (irule EXTREAL_SUM_IMAGE_POS >> simp[FORALL_PROD]) >>
    irule EQ_TRANS >> irule_at Any EXTREAL_SUM_IMAGE_DISJOINT_UNION >> rw[]
    >- (gs[DISJOINT_DEF,EXTENSION,FORALL_PROD] >> metis_tac[])
    >- (disj1_tac >> dsimp[FORALL_PROD,pos_not_neginf])
    >- (AP_TERM_TAC >> simp[EXTENSION,FORALL_PROD] >> metis_tac[])
QED

(* Theorem and proof by Claude, tweaked *)
Theorem discrete_prob_space_general_prod_measure_space:
    ∀cons m0 m1. discrete_prob_space m0 ∧ discrete_prob_space m1 ⇒
        discrete_prob_space (general_prod_measure_space cons m0 m1)
Proof
    rw[discrete_prob_space_alt]
    >- (irule discrete_measure_space_general_prod_measure_space >> simp[]) >>
    imp_res_tac discrete_measure_space_FINITE_mspace >>
    imp_res_tac discrete_measure_space_measure_singleton_pos >>
    simp[general_prod_measure_space,discrete_measure_space_general_prod_measure_sum] >>
    (* Total mass: ∑ over A × B of u {x} * v {y} factors as u A * v B = 1.   *)
    ‘{(x,y) | x ∈ m_space m0 ∧ y ∈ m_space m1 ∧ cons x y ∈ general_cross cons (m_space m0) (m_space m1)} =
     m_space m0 × m_space m1’ by (
        simp[EXTENSION,FORALL_PROD,IN_general_cross] >> metis_tac[]) >>
    pop_assum SUBST1_TAC >>
    ‘∑ (λ(x,y). measure m0 {x} * measure m1 {y}) (m_space m0 × m_space m1) =
     ∑ (λp. measure m0 {FST p} * measure m1 {SND p}) (m_space m0 × m_space m1)’ by (
        irule EXTREAL_SUM_IMAGE_EQ' >> simp[FORALL_PROD,FINITE_CROSS]) >>
    pop_assum SUBST1_TAC >>
    simp[le_mul,pos_not_neginf,GSYM EXTREAL_SUM_IMAGE_SUM_IMAGE] >>
    simp[le_mul,Once NESTED_EXTREAL_SUM_IMAGE_REVERSE_POS] >>
    imp_res_tac $ cj 2 $ iffLR discrete_measure_space_def >> gs[discrete_msp_def] >>
    ‘∑ (λx. measure m0 {x}) (m_space m0) = 1 ∧ ∑ (λy. measure m1 {y}) (m_space m1) = 1’ by (
        map_every (fn tms => qspecl_then tms mp_tac MEASURE_EXTREAL_SUM_IMAGE)
            [[‘m0’,‘m_space m0’],[‘m1’,‘m_space m1’]] >>
        simp[IN_APP,iffLR discrete_measure_space_def]) >>
    ‘∑ (λy. ∑ (λx. measure m0 {x} * measure m1 {y}) (m_space m0)) (m_space m1) =
     ∑ (λy. measure m1 {y}) (m_space m1)’ suffices_by simp[] >>
    irule EXTREAL_SUM_IMAGE_EQ' >> rw[] >>
    simp[Once mul_comm] >> 
    DEP_PURE_ONCE_REWRITE_TAC[EXTREAL_SUM_IMAGE_CMUL_POS] >> simp[]
QED

(* --------------- Loosening pair_operation_def ------------------------------*)

(*
TODO: Note to self:
trivialTheory.pos_fn_integral_cmult_clean depricated ->
lebesgueTheory.pos_fn_integral_cmul_general
*)

Definition pair_operation_weak_def:
    pair_operation_weak cons car cdr A D ⇔
    (∀a b. a ∈ A ∧ b ∈ D ⇒ car (cons a b) = a ∧ cdr (cons a b) = b) ∧
    ∀a b c d. a ∈ A ∧ c ∈ A ∧ b ∈ D ∧ d ∈ D ⇒ (cons a b = cons c d ⇔ a = c ∧ b = d)
End

Theorem general_prod_measure_general_cross:
    ∀cons car cdr m1 m2 A B. pair_operation_weak cons car cdr (m_space m1) (m_space m2) ∧
        measure_space m1 ∧ measure_space m2 ∧
        A ∈ measurable_sets m1 ∧ B ∈ measurable_sets m2 ⇒
        general_prod_measure cons m1 m2 (general_cross cons A B) =
        measure m1 A * measure m2 B
Proof
    rw[general_prod_measure_def] >> simp[GSYM pos_fn_integral_indicator] >>
    irule EQ_TRANS >> irule_at Any pos_fn_integral_cmul_general >>
    irule_at Any pos_fn_integral_pos >> simp[INDICATOR_FN_POS] >>
    irule_at Any IN_MEASURABLE_BOREL_INDICATOR >> qexists ‘B’ >> simp[] >>
    irule pos_fn_integral_cong >> simp[GSYM IMP_CONJ_THM,GSYM FORALL_AND_THM] >>
    qx_gen_tac ‘y’ >> strip_tac >> irule_at Any le_mul >>
    ntac 2 $ irule_at Any pos_fn_integral_pos >> simp[INDICATOR_FN_POS] >>
    simp[Once mul_comm] >> irule EQ_TRANS >>
    irule_at Any pos_fn_integral_cmul_general >> simp[INDICATOR_FN_POS] >>
    irule_at Any IN_MEASURABLE_BOREL_INDICATOR >> qexists ‘A’ >> simp[] >>
    irule pos_fn_integral_cong >> simp[GSYM IMP_CONJ_THM,GSYM FORALL_AND_THM] >>
    simp[le_mul,INDICATOR_FN_POS] >> qx_gen_tac ‘x’ >> strip_tac >>
    simp[indicator_fn_def,general_cross_def] >>
    gs[pair_operation_weak_def] >> first_x_assum $ qspecl_then [‘x’,‘y’] mp_tac >>
    ‘∀z. z ∈ A ⇒ z ∈ m_space m1’ by metis_tac[MEASURE_SPACE_IN_MSPACE] >>
    ‘∀z. z ∈ B ⇒ z ∈ m_space m2’ by metis_tac[MEASURE_SPACE_IN_MSPACE] >> rw[]
    >- (qexistsl [‘a’,‘b’] >> simp[] >> rw[] >> gs[])
    >- (qexistsl [‘a’,‘b’] >> simp[] >> Cases_on ‘y = b’ >> gs[])
    >- (qexistsl [‘a’,‘b’] >> simp[] >> rw[] >> gs[])
    >- metis_tac[]
QED

Theorem measure_space_general_prod_measure':
    ∀cons car cdr m1 m2. pair_operation_weak cons car cdr (m_space m1) (m_space m2) ∧
        sigma_finite_measure_space m1 ∧
        sigma_finite_measure_space m2 ⇒
        measure_space (general_prod_measure_space cons m1 m2)
Proof
    rw[] >> irule $ INST_TYPE [“:α” |-> “:(α # β)”,“:β” |-> “:γ”] measure_space_isomorphic >>
    irule_at Any measure_space_prod_measure >> ntac 2 $ first_assum $ irule_at Any >>
    simp[isomorphic_def,measure_preserving_def,in_measurability_preserving_alt] >>
    qexists ‘λ(a,b). cons a b’ >> simp[PULL_EXISTS,GSYM CONJ_ASSOC] >>
    qexistsl [‘prod_sets (measurable_sets m1) (measurable_sets m2)’,
        ‘general_prod cons (measurable_sets m1) (measurable_sets m2)’] >>
    gs[sigma_finite_measure_space_def] >> rpt conj_asm1_tac
    >- (simp[prod_measure_space_def,prod_sigma_def,SIGMA_REDUCE])
    >- (simp[general_prod_measure_space_def,general_sigma_def,SIGMA_REDUCE])
    >- (rw[subset_class_def,m_space_prod_measure_space] >>
        irule SUBSET_CROSS >> simp[MEASURABLE_SETS_SUBSET_SPACE])
    >- (rw[subset_class_def,general_prod_measure_space_def,general_cross_def,general_prod_def,SUBSET_DEF] >>
        gs[] >> irule_at Any EQ_REFL >> simp[MEASURE_SPACE_IN_MSPACE,SF SFY_ss])
    >- (simp[BIJ_IFF_INV] >>
        simp[FORALL_PROD,prod_measure_space_def,general_prod_measure_space_def,general_cross_def] >>
        rw[] >- (irule_at Any EQ_REFL >> simp[]) >>
        qexists ‘λc. (car c,cdr c)’ >> gs[pair_operation_weak_def,PULL_EXISTS])
    >- (simp[PULL_EXISTS] >> qx_genl_tac [‘s1’,‘s2’] >> rw[] >>
        simp[general_prod_def] >> qexistsl [‘s1’,‘s2’] >> simp[EXTENSION,general_cross_def] >>
        qx_gen_tac ‘c’ >> rw[EQ_IMP_THM]
        >- (rename [‘FST z’] >> Cases_on ‘z’ >> rename [‘(a,b)’] >>
            gs[] >> irule_at Any EQ_REFL >> simp[])
        >- (qexists ‘(a,b)’ >> simp[]))
    >- (simp[general_prod_def,PULL_EXISTS] >> qx_genl_tac [‘s1’,‘s2’] >> rw[] >>
        qexistsl [‘s1’,‘s2’] >> simp[EXTENSION,FORALL_PROD] >>
        qx_genl_tac [‘x’,‘y’] >> simp[general_cross_def,m_space_prod_measure_space] >>
        simp[EQ_IMP_THM] >> conj_tac >> strip_tac
        >- (gs[BIJ_DEF,INJ_DEF] >> first_x_assum $ qspecl_then [‘(x,y)’,‘(a,b)’] mp_tac >>
            simp[m_space_prod_measure_space,MEASURE_SPACE_IN_MSPACE,SF SFY_ss])
        >- (simp[MEASURE_SPACE_IN_MSPACE,SF SFY_ss] >> irule_at Any EQ_REFL >> simp[]))
    >- (rw[prod_measure_space_def,prod_measure_def,general_prod_measure_space_def] >>
        irule pos_fn_integral_cong >> simp[GSYM IMP_CONJ_THM,GSYM FORALL_AND_THM] >>
        qx_gen_tac ‘y’ >> strip_tac >> irule_at Any pos_fn_integral_cong >>
        ntac 2 $ irule_at Any pos_fn_integral_pos >> simp[INDICATOR_FN_POS] >>
        qx_gen_tac ‘x’ >> rw[indicator_fn_def] >- gs[] >>
        rename [‘c ∈ s’] >> Cases_on ‘c’ >> rename [‘(a,b) ∈ s’] >>
        gs[BIJ_DEF,INJ_DEF] >> CCONTR_TAC >>
        first_x_assum $ qspecl_then [‘(x,y)’,‘(a,b)’] mp_tac >> gs[m_space_prod_measure_space] >>
        ntac 2 $ dxrule_then assume_tac SIGMA_ALGEBRA_SIGMA >>
        gs[GSYM measurable_sets_prod_measure_space] >>
        ntac 2 $ dxrule_then assume_tac SIGMA_ALGEBRA_SUBSET_CLASS >>
        gs[] >> pop_assum kall_tac >> gs[subset_class_def] >>
        pop_assum $ dxrule >> simp[SUBSET_DEF,FORALL_PROD] >>
        disch_then drule >> simp[] >> rw[] >> CCONTR_TAC >> gs[])
QED

Theorem prob_space_general_prod_measure:
    ∀cons car cdr m1 m2. pair_operation_weak cons car cdr (m_space m1) (m_space m2) ∧
        prob_space m1 ∧ prob_space m2 ⇒
        prob_space (general_prod_measure_space cons m1 m2)
Proof
    rw[] >> simp[prob_space_def] >>
    irule_at Any measure_space_general_prod_measure' >> last_assum $ irule_at Any >>
    simp[prob_space_sigma_finite_measure_space] >>
    gs[prob_space_def,general_prod_measure_space_def,GSYM general_prod_measure_def] >>
    irule EQ_TRANS >> irule_at Any general_prod_measure_general_cross >>
    last_assum $ irule_at Any >> simp[MEASURE_SPACE_MSPACE_MEASURABLE]
QED

(* -------------------------------------------------------------------------- *)
(* Memoryless channel probability                                             *)
(*                                                                            *)
(* Takes a channel W, input x, and output y, and returns the probability      *)
(* of returning output y given input x.                                       *)
(* -------------------------------------------------------------------------- *)
Definition mcp_def:
    mcp W x y = mcchannel W x {y}
End

Theorem mcp_alt:
    mcp = λW x y. mcchannel W x {y}
Proof
    simp[FUN_EQ_THM,mcp_def]
QED

Theorem measure_mcprob_space:
    ∀W x. measure (mcprob_space W x) = mcchannel W x
Proof
    rw[mcprob_space_alt]
QED

(* -------------------------------------------------------------------------- *)
(* Checks if a memoryless channel is a binary memoryless channel, i.e. it     *)
(* has two possible inputs                                                    *)
(* -------------------------------------------------------------------------- *)
Definition binary_mc_def:
    binary_mc W ⇔ CARD (mcdomain W) = 2
End

(* -------------------------------------------------------------------------- *)
(* Checks if a memoryless channel is a discrete memoryless channel.           *)
(*                                                                            *)
(* It should have a finite set of inputs and a finite set of outputs.         *)
(*                                                                            *)
(* We want to be able to specify the probability of each individual output    *)
(* given each individual input, so we reqruire that each singleton is an      *)
(* event.                                                                     *)
(* -------------------------------------------------------------------------- *)
Definition discrete_mc_def:
    discrete_mc W ⇔ FINITE (mcdomain W) ∧ FINITE (mccodomain W) ∧
        ∀y. y ∈ mccodomain W ⇒ {y} ∈ mcevents W
End

Theorem mcevents_discrete:
    ∀W. discrete_mc W ⇒ mcevents W = POW (mccodomain W)
Proof
    rw[discrete_mc_def] >>
    qspec_then ‘W’ assume_tac memoryless_channel_wf_sigma_algebra_property >>
    gs[mcsigma_alt] >> irule SUBSET_ANTISYM >> conj_tac
    >- (simp[SUBSET_DEF] >> simp[IN_POW] >>
        dxrule SIGMA_ALGEBRA_SUBSET_CLASS >> simp[subset_class_def]) >>
    simp[SUBSET_DEF] >> simp[IN_POW] >>
    qx_gen_tac ‘s’ >> strip_tac >>
    dxrule SIGMA_ALGEBRA_COUNTABLE_UNION >> simp[subsets_def] >>
    disch_then $ qspec_then ‘IMAGE (λx. {x}) s’ mp_tac >>
    ‘BIGUNION (IMAGE (λx. {x}) s) = s’ by simp[Once EXTENSION,PULL_EXISTS] >>
    pop_assum SUBST1_TAC >> disch_then irule >>
    simp[SUBSET_DEF,PULL_EXISTS] >> reverse $ conj_tac
    >- (rw[] >> first_x_assum irule >> gs[SUBSET_DEF]) >>
    irule cardinalTheory.COUNTABLE_IMAGE >> irule finite_countable >>
    simp[SUBSET_FINITE,SF SFY_ss]
QED

Theorem mcsigma_discrete:
    ∀W. discrete_mc W ⇒ mcsigma W = (mccodomain W,POW (mccodomain W))
Proof
    simp[mcsigma_alt,mcevents_discrete]
QED

Theorem discrete_mc_discrete_prob_space_channel:
    ∀W x. discrete_mc W ∧ x ∈ mcdomain W ⇒ discrete_prob_space (mcprob_space W x)
Proof
    rw[] >> drule_then assume_tac memoryless_channel_wf_prob_space_property >>
    simp[discrete_prob_space_def,discrete_msp_def] >>
    drule_then assume_tac mcsigma_discrete >>
    gs[discrete_mc_def,mcsigma_alt] >> simp[mcprob_space_alt]
QED

(* Reading the components back out of a channel built from a wf rep.          *)
(* Theorem and proof by Claude *)
Theorem memoryless_channel_ABS_components:
    ∀W. wf_memoryless_channel W ⇒
        mcdomain (memoryless_channel_ABS W) = mcdomain0 W ∧
        mcsigma (memoryless_channel_ABS W) = mcsigma0 W ∧
        mccodomain (memoryless_channel_ABS W) = mccodomain0 W ∧
        mcevents (memoryless_channel_ABS W) = mcevents0 W ∧
        mcchannel (memoryless_channel_ABS W) = mcchannel0 W ∧
        mcprob_space (memoryless_channel_ABS W) = mcprob_space0 W
Proof
    rw[memoryless_channel_ABSREP] >>
    simp[mcdomain_def,mcsigma_def,mccodomain_def,mcevents_def,mcchannel_def,mcprob_space_def,
         quotientTheory.FUN_MAP_THM]
QED

(* TODO: figure out consistent variable name scheme *)
(* A discrete channel is determined by its single-output probabilities.      *)
(* Proof by Claude *)
Theorem mc_mcchannel_sum_discrete:
    ∀W x ys. discrete_mc W ∧ x ∈ mcdomain W ∧ ys ∈ mcevents W ⇒
        mcchannel W x ys = ∑ (λy. mcp W x y) ys
Proof
    rpt strip_tac >>
    ‘mcevents W = POW (mccodomain W)’ by (
        imp_res_tac mcsigma_discrete >> gs[mcsigma_alt]) >>
    ‘prob_space (mccodomain W,POW (mccodomain W),mcchannel W x)’ by
        metis_tac[memoryless_channel_wf_prob_space_property,mcprob_space_alt] >>
    gs[discrete_mc_def,prob_space_def,IN_POW,mcp_def] >>
    qspecl_then [‘(mccodomain W,POW (mccodomain W),mcchannel W x)’,‘ys’] mp_tac
        MEASURE_EXTREAL_SUM_IMAGE >>
    simp[measure_def,measurable_sets_def,IN_POW] >> disch_then irule >>
    metis_tac[SUBSET_FINITE,SUBSET_DEF]
QED

Theorem mc_mcchannel_sum_discrete':
    ∀W f. discrete_mc W ∧
        (∀x y. x ∈ mcdomain W ∧ y ∈ mccodomain W ⇒ mcp W x y = f x y) ⇒
        ∀x ys. x ∈ mcdomain W ∧ ys ∈ mcevents W ⇒
        mcchannel W x ys = ∑ (λy. f x y) ys
Proof
    rw[mc_mcchannel_sum_discrete] >> irule EXTREAL_SUM_IMAGE_EQ' >>
    gs[mcevents_discrete,IN_POW] >> irule_at Any SUBSET_FINITE >>
    first_assum $ irule_at Any >> simp[iffLR discrete_mc_def] >> rw[] >>
    first_assum $ irule_at Any >> gs[SUBSET_DEF]
QED

(*** Meta Lifting Definition ***)

(* prove above wf under some conditions *)
Definition meta_lift_channel_rep_def:
    meta_lift_channel_rep (upx:α->γ) (downx:γ->α) (upy:β->δ) (downy:δ->β) W = (
        IMAGE upx (mcdomain W),
        (IMAGE upy (mccodomain W), IMAGE (IMAGE upy) (mcevents W)),
        (λxl yls. mcchannel W (downx xl) (IMAGE downy yls)))
End

(* The lifted output space is an isomorphic copy of W's, transported by upy. *)
(* Theorem and proof by Claude *)
Theorem wf_memoryless_channel_meta_lift_channel:
    ∀upx downx upy downy W.
        (∀x. x ∈ mcdomain W ⇒ downx (upx x) = x) ∧
        (∀y. y ∈ mccodomain W ⇒ downy (upy y) = y) ⇒
        wf_memoryless_channel (meta_lift_channel_rep upx downx upy downy W)
Proof
    rpt gen_tac >> strip_tac >>
    ‘sigma_algebra (mccodomain W,mcevents W)’ by
        metis_tac[memoryless_channel_wf_sigma_algebra_property,mcsigma_alt] >>
    ‘BIJ upy (mccodomain W) (IMAGE upy (mccodomain W))’ by (
        simp[BIJ_DEF,INJ_DEF,SURJ_DEF] >> metis_tac[]) >>
    ‘∀s. s ∈ mcevents W ⇒ s ⊆ mccodomain W’ by (
        rw[] >> drule_then (qspec_then ‘s’ mp_tac) SIGMA_ALGEBRA_SUBSET_SPACE >>
        simp[space_def,subsets_def]) >>
    ‘∀s. s ⊆ mccodomain W ⇒ IMAGE downy (IMAGE upy s) = s’ by (
        rw[Once EXTENSION] >> metis_tac[SUBSET_DEF]) >>
    ‘∀s. s ⊆ mccodomain W ⇒ PREIMAGE upy (IMAGE upy s) ∩ mccodomain W = s’ by (
        rw[Once EXTENSION,PREIMAGE_def] >> metis_tac[SUBSET_DEF]) >>
    ‘sigma_algebra (IMAGE upy (mccodomain W),IMAGE (IMAGE upy) (mcevents W))’ by (
        qspecl_then [‘(mccodomain W,mcevents W)’,‘IMAGE upy (mccodomain W)’,‘upy’] mp_tac
            IMAGE_SIGMA_ALGEBRA >> simp[space_def,subsets_def]) >>
    simp[wf_memoryless_channel_def,meta_lift_channel_rep_def,mcsigma0_def,mcdomain0_def,
         mcprob_space0_def,mccodomain0_def,mcevents0_def,mcchannel0_def,PULL_EXISTS] >>
    qx_gen_tac ‘x’ >> strip_tac >>
    ‘prob_space (mccodomain W,mcevents W,mcchannel W x)’ by
        metis_tac[memoryless_channel_wf_prob_space_property,mcprob_space_alt] >>
    simp[prob_space_def] >> reverse conj_tac >- gs[prob_space_def] >>
    (* drule rather than irule: the theorem's type variables clash with ours. *)
    ‘measure_space (mccodomain W,mcevents W,mcchannel W x)’ by gs[prob_space_def] >>
    drule_then irule measure_space_isomorphic >>
    simp[isomorphic_def] >> qexists_tac ‘upy’ >>
    simp[in_measure_preserving,in_measurability_preserving,PULL_EXISTS]
QED

Definition meta_lift_channel_def:
    meta_lift_channel (upx:α->γ) (downx:γ->α) (upy:β->δ) (downy:δ->β) W =
        memoryless_channel_ABS (meta_lift_channel_rep upx downx upy downy W)
End

(* Theorem(s) and proof by Claude, reworked *)
Theorem meta_lift_channel_components:
    ∀upx downx upy downy W.
        (∀x. x ∈ mcdomain W ⇒ downx (upx x) = x) ∧
        (∀y. y ∈ mccodomain W ⇒ downy (upy y) = y) ⇒
        mcdomain (meta_lift_channel upx downx upy downy W) = IMAGE upx (mcdomain W) ∧
        mccodomain (meta_lift_channel upx downx upy downy W) = IMAGE upy (mccodomain W) ∧
        mcevents (meta_lift_channel upx downx upy downy W) =
            IMAGE (IMAGE upy) (mcevents W)
Proof
    rpt gen_tac >> strip_tac >>
    drule_all wf_memoryless_channel_meta_lift_channel >> strip_tac >>
    simp[meta_lift_channel_def,memoryless_channel_ABS_components] >>
    simp[meta_lift_channel_rep_def,mcdomain0_def,mccodomain0_def,mcevents0_def,
         mcsigma0_def,mcchannel0_def]
QED

Theorem discrete_mc_meta_lift_channel:
    ∀upx downx upy downy W. discrete_mc W ∧
        (∀x. x ∈ mcdomain W ⇒ downx (upx x) = x) ∧
        (∀y. y ∈ mccodomain W ⇒ downy (upy y) = y) ⇒
        discrete_mc (meta_lift_channel upx downx upy downy W)
Proof
    rw[] >> simp[discrete_mc_def,meta_lift_channel_components,PULL_EXISTS] >>
    ntac 2 $ irule_at Any IMAGE_FINITE >> simp[iffLR discrete_mc_def] >>
    qx_gen_tac ‘y’ >> strip_tac >> qexists ‘{y}’ >>
    simp[IMAGE_SING] >> gs[discrete_mc_def]
QED

Theorem meta_lift_channel_prob:
    ∀upx downx upy downy W.
        (∀x. x ∈ mcdomain W ⇒ downx (upx x) = x) ∧
        (∀y. y ∈ mccodomain W ⇒ downy (upy y) = y) ⇒
        (∀xl yl. mcp (meta_lift_channel upx downx upy downy W) xl yl = mcp W (downx xl) (downy yl)) ∧
        ∀xl yls. mcchannel (meta_lift_channel upx downx upy downy W) xl yls =
            mcchannel W (downx xl) (IMAGE downy yls)
Proof
    rpt gen_tac >> strip_tac >> conj_asm2_tac >- rw[mcp_def] >>
    drule_all wf_memoryless_channel_meta_lift_channel >>
    simp[meta_lift_channel_def,memoryless_channel_ABS_components,
        meta_lift_channel_rep_def,mcchannel0_def]
QED

Definition list_lift_channel_def:
    list_lift_channel = meta_lift_channel (λa:α. [a]) HD (λb:β. [b]) HD
End

(* Base case of the power channel.                                           *)
(* Theorem(s) and proof by Claude, reworked *)
Theorem discrete_mc_list_lift_channel:
    ∀W. discrete_mc W ⇒ discrete_mc (list_lift_channel W)
Proof
    rw[list_lift_channel_def] >> irule discrete_mc_meta_lift_channel >> simp[]
QED

Theorem list_lift_channel_components_discrete:
    ∀W. discrete_mc W ⇒
        mcdomain (list_lift_channel W) = GEN_LIST_SET 1 (mcdomain W) ∧
        mccodomain (list_lift_channel W) = GEN_LIST_SET 1 (mccodomain W) ∧
        mcevents (list_lift_channel W) = POW (GEN_LIST_SET 1 (mccodomain W))
Proof
    gen_tac >> strip_tac >>
    simp[discrete_mc_list_lift_channel,mcevents_discrete] >> csimp[] >>
    simp[list_lift_channel_def,GEN_LIST_SET_1] >>
    qspecl_then [‘λx. [x]’,‘HD’,‘λy:β. [y]’,‘HD:β list -> β’,‘W’]
        mp_tac meta_lift_channel_components >>
    simp[]
QED

Theorem list_lift_channel_prob:
    ∀W. (∀xl yl. mcp (list_lift_channel W) xl yl = mcp W (HD xl) (HD yl)) ∧
        (∀xl yls. mcchannel (list_lift_channel W) xl yls = mcchannel W (HD xl) (IMAGE HD yls))
Proof
    gen_tac >> simp[list_lift_channel_def] >>
    irule meta_lift_channel_prob >> simp[]
QED

Definition list_lift_range_channel_def:
    list_lift_range_channel = meta_lift_channel I I (λy:β. [y]) HD
End

Definition INL_lift_channel_def:
    INL_lift_channel = meta_lift_channel I I INL OUTL
End

Definition INR_lift_channel_def:
    INR_lift_channel = meta_lift_channel I I INR OUTR
End

(*** Boolean reskins ***)

Datatype:
    BIT = ZERO | ONE
End

Definition BIT_XOR_DEF:
    BIT_XOR ZERO ZERO = ZERO ∧
    BIT_XOR ZERO ONE = ONE ∧
    BIT_XOR ONE ZERO = ONE ∧
    BIT_XOR ONE ONE = ZERO
End

Definition BIT_NOT_DEF:
    BIT_NOT ZERO = ONE ∧
    BIT_NOT ONE = ZERO
End

Theorem UNIV_BIT:
    𝕌(:BIT) = {ZERO; ONE}
Proof
    simp[EXTENSION] >> Cases >> simp[]
QED

Theorem FINITE_UNIV_BIT:
    FINITE 𝕌(:BIT)
Proof
    simp[UNIV_BIT]
QED

(*** Compound Channels ***)

Definition basic_fusion_channel_rep_def:
    basic_fusion_channel_rep splitn W0 W1 = (
        general_cross $++ (mcdomain W0) (mcdomain W1),
        general_sigma $++ (mcsigma W0) (mcsigma W1),
        (λx01. let x0 = TAKE splitn x01; x1 = DROP splitn x01 in
            general_prod_measure $++ (mcprob_space W0 x0) (mcprob_space W1 x1)))
End

Theorem wf_memoryless_channel_basic_fusion_channel:
    ∀splitin splitout W0 W1. (∀x0. x0 ∈ mcdomain W0 ⇒ LENGTH x0 = splitin) ∧
        (∀y0. y0 ∈ mccodomain W0 ⇒ LENGTH y0 = splitout) ⇒
        wf_memoryless_channel (basic_fusion_channel_rep splitin W0 W1)
Proof
    rw[] >> simp[wf_memoryless_channel_def,mcprob_space_alt] >> conj_asm1_tac
    >- (rw[basic_fusion_channel_rep_def,mcsigma0_def] >>
        irule sigma_algebra_general_sigma >>
        simp[memoryless_channel_wf_sigma_algebra_property,SIGMA_ALGEBRA_SUBSET_CLASS]) >>
    qx_gen_tac ‘x’ >>
    rw[basic_fusion_channel_rep_def,mcdomain0_def,mcprob_space0_def,
        mccodomain0_def,mcevents0_def,mcchannel0_def,mcsigma0_def] >>
    simp[general_sigma_def] >> ntac 2 $ simp[Once $ GSYM SIGMA_REDUCE] >>
    qspecl_then [‘$++’,‘mcprob_space W0 (TAKE splitin x)’,‘mcprob_space W1 (DROP splitin x)’] mp_tac $
        SRULE [GSYM general_prod_measure_def] $ GSYM general_prod_measure_space >>
    simp[mcprob_space_alt,GSYM general_sigma_def,mcsigma_alt] >> disch_then kall_tac >>
    irule prob_space_general_prod_measure >> simp[GSYM mcprob_space_alt] >>
    ntac 2 $ irule_at Any memoryless_channel_wf_prob_space_property >>
    qexistsl [‘DROP splitout’,‘TAKE splitout’] >>
    gvs[general_cross_def,pair_operation_weak_def] >>
    rename [‘x ⧺ y’] >> ‘splitin = LENGTH x’ by simp[] >> pop_assum SUBST1_TAC >>
    simp[FIRSTN_LENGTH_APPEND,DROP_LENGTH_APPEND] >> ntac 3 $ pop_assum kall_tac >>
    conj_tac
    >- (qx_genl_tac [‘x’,‘y’] >> strip_tac >> ‘splitout = LENGTH x’ by simp[] >>
        pop_assum SUBST1_TAC >> simp[FIRSTN_LENGTH_APPEND,DROP_LENGTH_APPEND]) >>
    rw[] >> qspecl_then [‘a’,‘b’,‘c’,‘d’] mp_tac $ cj 1 APPEND_11_LENGTH >> simp[]
QED

Theorem sigma_algebra_general_sigma_weak:
    ∀cons A B. sigma_algebra A ∧ sigma_algebra B ⇒ sigma_algebra (general_sigma cons A B)
Proof
    rw[] >> irule sigma_algebra_general_sigma >> simp[SIGMA_ALGEBRA_SUBSET_CLASS]
QED

Theorem wf_memoryless_channel_basic_fusion_channel_discrete:
    ∀n W0 W1. discrete_mc W0 ∧ discrete_mc W1 ∧
        (∀x0. x0 ∈ mcdomain W0 ⇒ LENGTH x0 = n) ⇒
        wf_memoryless_channel (basic_fusion_channel_rep n W0 W1)
Proof
    rw[wf_memoryless_channel_def,basic_fusion_channel_rep_def,
        mcprob_space0_def,mcsigma0_def,mcdomain0_def,mccodomain0_def,mcevents0_def,mcchannel0_def]
    >- simp[memoryless_channel_wf_sigma_algebra_property,sigma_algebra_general_sigma_weak] >> 
    gvs[IN_general_cross] >>
    ‘TAKE n (a ++ b) = a ∧ DROP n (a ++ b) = b’ by (
        res_tac >> gvs[TAKE_APPEND1,DROP_APPEND1]) >>
    ‘prob_space (general_prod_measure_space $++ (mcprob_space W0 a) (mcprob_space W1 b))’ suffices_by
        simp[general_prod_measure_space,general_sigma_def,sigma_def,
            mcprob_space_alt,mcsigma_alt] >>
    irule $ cj 1 $ iffLR discrete_prob_space_def >>
    irule discrete_prob_space_general_prod_measure_space >>
    simp[discrete_mc_discrete_prob_space_channel]
QED

Definition basic_fusion_channel_def:
    basic_fusion_channel splitn W0 W1 = memoryless_channel_ABS
        (basic_fusion_channel_rep splitn W0 W1)
End

(* Theorem(s) and proof by Claude, reworked *)
Theorem basic_fusion_channel_components_discrete:
    ∀splitin W0 W1. discrete_mc W0 ∧ discrete_mc W1 ∧
        (∀x0. x0 ∈ mcdomain W0 ⇒ LENGTH x0 = splitin) ⇒
        mcdomain (basic_fusion_channel splitin W0 W1) =
            general_cross $++ (mcdomain W0) (mcdomain W1) ∧
        mccodomain (basic_fusion_channel splitin W0 W1) =
            general_cross $++ (mccodomain W0) (mccodomain W1) ∧
        mcevents (basic_fusion_channel splitin W0 W1) =
            POW (general_cross $++ (mccodomain W0) (mccodomain W1))
Proof
    rpt gen_tac >> strip_tac >>
    drule_all_then assume_tac wf_memoryless_channel_basic_fusion_channel_discrete >>
    simp[basic_fusion_channel_def,memoryless_channel_ABS_components] >>
    simp[basic_fusion_channel_rep_def,mcdomain0_def,mccodomain0_def,mcevents0_def,mcsigma0_def] >>
    simp[mcsigma_discrete,iffLR discrete_mc_def,general_sigma_POW_FINITE]
QED

Theorem discrete_mc_basic_fusion_channel:
    ∀splitin W0 W1. discrete_mc W0 ∧ discrete_mc W1 ∧
        (∀x0. x0 ∈ mcdomain W0 ⇒ LENGTH x0 = splitin) ⇒
        discrete_mc (basic_fusion_channel splitin W0 W1)
Proof
    rw[] >> simp[discrete_mc_def,basic_fusion_channel_components_discrete,IN_POW] >>
    simp[iffLR discrete_mc_def,FINITE_general_cross]
QED

Theorem basic_fusion_channel_prob_discrete:
    ∀splitin splitout W0 W1. discrete_mc W0 ∧ discrete_mc W1 ∧
        (∀x0. x0 ∈ mcdomain W0 ⇒ LENGTH x0 = splitin) ∧
        (∀y0. y0 ∈ mccodomain W0 ⇒ LENGTH y0 = splitout) ⇒
        (∀xl yl. xl ∈ mcdomain (basic_fusion_channel splitin W0 W1) ∧
            yl ∈ mccodomain (basic_fusion_channel splitin W0 W1) ⇒
            mcp (basic_fusion_channel splitin W0 W1) xl yl =
                mcp W0 (TAKE splitin xl) (TAKE splitout yl) *
                mcp W1 (DROP splitin xl) (DROP splitout yl)) ∧
        (∀xl yls. xl ∈ mcdomain (basic_fusion_channel splitin W0 W1) ∧
            yls ∈ mcevents (basic_fusion_channel splitin W0 W1) ⇒
            mcchannel (basic_fusion_channel splitin W0 W1) xl yls =
                ∑ (λyl. mcp W0 (TAKE splitin xl) (TAKE splitout yl) *
                        mcp W1 (DROP splitin xl) (DROP splitout yl)) yls)
Proof
    rpt gen_tac >> strip_tac >> reverse $ conj_asm1_tac
    >- (ho_match_mp_tac mc_mcchannel_sum_discrete' >>
        simp[discrete_mc_basic_fusion_channel]) >>
    rw[mcp_def,basic_fusion_channel_def,wf_memoryless_channel_basic_fusion_channel_discrete,
        memoryless_channel_ABS_components,mcchannel0_def] >>
    simp[basic_fusion_channel_rep_def] >>
    qspecl_then [‘splitout’,‘mcprob_space W0 (TAKE splitin xl)’,‘mcprob_space W1 (DROP splitin xl)’,‘{yl}’]
        mp_tac discrete_measure_space_general_prod_measure_APPEND_sum >>
    simp[measure_mcprob_space] >> disch_then irule >>
    ntac 2 $ irule_at Any $ cj 1 $ iffLR discrete_prob_space_alt >>
    ntac 2 $ irule_at Any $ discrete_mc_discrete_prob_space_channel >> simp[] >>
    pop_assum mp_tac >>
    simp[basic_fusion_channel_rep_def,mccodomain0_def,mcsigma0_def,
        general_prod_measure_space_def,mcprob_space_alt,mcsigma_discrete,mcevents_discrete] >>
    simp[iffLR discrete_mc_def,general_sigma_POW_FINITE,IN_POW] >> disch_then kall_tac >>
    pop_assum mp_tac >>
    simp[basic_fusion_channel_rep_def,mcdomain0_def,general_cross_def,PULL_EXISTS] >>
    rpt gen_tac >> strip_tac >>
    ‘TAKE splitin (a ++ b) = a ∧ DROP splitin (a ++ b) = b’ by (
        res_tac >> gvs[TAKE_APPEND1,DROP_APPEND1]) >>
    simp[]
QED

Definition basic_power_channel_def:
    basic_power_channel 0 W = list_lift_channel W ∧
    basic_power_channel (SUC n) W =
        basic_fusion_channel (2 ** n) (basic_power_channel n W) (basic_power_channel n W)
End

(* The induction is carried on single-output probabilities; the event-level *)
(* statement then follows from discrete_mc_mcchannel_sum.                     *)
(* Some lemmas and proof by Claude, reworked *)
Theorem basic_power_channel_discrete_ih_lemma[local]:
    ∀W. discrete_mc W ⇒ ∀n.
        discrete_mc (basic_power_channel n W) ∧
        mcdomain (basic_power_channel n W) = GEN_LIST_SET (2 ** n) (mcdomain W) ∧
        mccodomain (basic_power_channel n W) = GEN_LIST_SET (2 ** n) (mccodomain W) ∧
        mcevents (basic_power_channel n W) = POW (GEN_LIST_SET (2 ** n) (mccodomain W)) ∧
        ∀xl yl. xl ∈ GEN_LIST_SET (2 ** n) (mcdomain W) ∧
            yl ∈ GEN_LIST_SET (2 ** n) (mccodomain W) ⇒
            mcp (basic_power_channel n W) xl yl =
                EXTREAL_PROD_IMAGE (λi. mcp W (EL i xl) (EL i yl)) (count (2 ** n))
Proof
    gen_tac >> strip_tac >> Induct
    >- simp[basic_power_channel_def,discrete_mc_list_lift_channel,
        list_lift_channel_components_discrete,list_lift_channel_prob] >>
    (* P (SUC n) fuses two copies of P n, splitting inputs and outputs at N.  *)
    (* Numerals are overloaded, so the arithmetic needs :num annotations.     *)
    gs[] >> strip_tac >> simp[basic_power_channel_def]
    >- (irule discrete_mc_basic_fusion_channel >> simp[GEN_LIST_SET_DEF]) >>
    ‘(2:num) ** SUC n = 2 ** n + 2 ** n’ by simp[EXP] >> pop_assum SUBST1_TAC >>
    qabbrev_tac ‘N = (2:num) ** n’ >> qabbrev_tac ‘WN = basic_power_channel n W’ >>
    ‘∀x0. x0 ∈ mcdomain WN ⇒ LENGTH x0 = N’ by simp[GEN_LIST_SET_DEF] >>
    ‘∀y0. y0 ∈ mccodomain WN ⇒ LENGTH y0 = N’ by simp[GEN_LIST_SET_DEF] >>
    qspecl_then [‘N’,‘N’,‘WN’,‘WN’] mp_tac $ cj 1 basic_fusion_channel_prob_discrete >>
    csimp[] >> disch_then kall_tac >>
    qspecl_then [‘N’,‘WN’,‘WN’] mp_tac basic_fusion_channel_components_discrete >>
    simp[] >> disch_then kall_tac >> csimp[] >>
    simp[general_cross_APPEND_GEN_LIST_SET] >> rw[] >>
    qspecl_then [‘N’,‘N’,‘mcdomain W’,‘xl’] mp_tac TAKE_DROP_GEN_LIST_SET >>
    qspecl_then [‘N’,‘N’,‘mccodomain W’,‘yl’] mp_tac TAKE_DROP_GEN_LIST_SET >>
    simp[] >> rw[] >>
    REWRITE_TAC[TIMES2,EXTREAL_PROD_IMAGE_COUNT_ADD] >> BETA_TAC >> MK_COMB_TAC
    >- (AP_TERM_TAC >> irule EXTREAL_PROD_IMAGE_EQ >> gs[GEN_LIST_SET_DEF,EL_TAKE]) >>
    irule EXTREAL_PROD_IMAGE_EQ >> gs[GEN_LIST_SET_DEF,EL_DROP]
QED

Theorem discrete_mc_basic_power_channel:
    ∀W. discrete_mc W ⇒ ∀n. discrete_mc (basic_power_channel n W)
Proof
    simp[basic_power_channel_discrete_ih_lemma]
QED

Theorem basic_power_channel_components_discrete:
    ∀W. discrete_mc W ⇒ ∀n.
        mcdomain (basic_power_channel n W) = GEN_LIST_SET (2 ** n) (mcdomain W) ∧
        mccodomain (basic_power_channel n W) = GEN_LIST_SET (2 ** n) (mccodomain W) ∧
        mcevents (basic_power_channel n W) = POW (GEN_LIST_SET (2 ** n) (mccodomain W))
Proof
    simp[basic_power_channel_discrete_ih_lemma]
QED

Theorem basic_power_channel_prob_discrete:
    ∀W. discrete_mc W ⇒ ∀n.
        (∀xl yl. xl ∈ mcdomain (basic_power_channel n W) ∧
            yl ∈ mccodomain (basic_power_channel n W) ⇒
            mcp (basic_power_channel n W) xl yl =
                EXTREAL_PROD_IMAGE (λi. mcp W (EL i xl) (EL i yl)) (count (2 ** n))) ∧
        ∀xl yls. xl ∈ mcdomain (basic_power_channel n W) ∧
            yls ∈ mcevents (basic_power_channel n W) ⇒
            mcchannel (basic_power_channel n W) xl yls =
                ∑ (λyl. EXTREAL_PROD_IMAGE (λi. mcp W (EL i xl) (EL i yl)) (count (2 ** n))) yls
Proof
    gen_tac >> strip_tac >> gen_tac >>
    drule_then assume_tac discrete_mc_basic_power_channel >>
    csimp[mc_mcchannel_sum_discrete'] >>
    drule $ cj 5 basic_power_channel_discrete_ih_lemma >>
    simp[basic_power_channel_discrete_ih_lemma]
QED

Definition XOR_fusion_channel_rep_def:
    XOR_fusion_channel_rep splitn W0 W1 = (
        general_cross $++ (mcdomain W0) (mcdomain W1),
        general_sigma $++ (mcsigma W0) (mcsigma W1),
        (λx01. let x0 = TAKE splitn x01; x1 = DROP splitn x01 in
            general_prod_measure $++ (mcprob_space W0 (MAP2 BIT_XOR x0 x1)) (mcprob_space W1 x1)))
End

Definition XOR_fusion_channel_def:
    XOR_fusion_channel splitn W0 W1 = memoryless_channel_ABS (XOR_fusion_channel_rep splitn W0 W1)
End

Definition function_compose_channel_rep_def:
    function_compose_channel_rep W f =
        (mcdomain W,mcsigma W,mcchannel W ∘ f)
End

Definition function_compose_channel_def:
    function_compose_channel W f = memoryless_channel_ABS (function_compose_channel_rep W f)
End

Theorem wf_memoryless_channel_function_compose_channel_rep:
    ∀W f. f ∈ (mcdomain W → mcdomain W) ⇒
        wf_memoryless_channel (function_compose_channel_rep W f)
Proof
    rw[] >>
    simp[wf_memoryless_channel_def,function_compose_channel_rep_def,mcsigma0_def,mcdomain0_def] >>
    simp[memoryless_channel_wf_sigma_algebra_property] >>
    rw[] >> gs[FUNSET] >> first_x_assum $ dxrule_then assume_tac >>
    dxrule memoryless_channel_wf_prob_space_property >>
    simp[mcprob_space_def,memoryless_channel_REP_alt,mcprob_space0_def,
        mccodomain0_def,mcevents0_def,mcsigma0_def,mcchannel0_def]
QED

Theorem function_compose_channel_components:
    ∀W f. f ∈ (mcdomain W → mcdomain W) ⇒
        mcdomain (function_compose_channel W f) = mcdomain W ∧
        mccodomain (function_compose_channel W f) = mccodomain W ∧
        mcevents (function_compose_channel W f) = mcevents W ∧
        mcchannel (function_compose_channel W f) = mcchannel W ∘ f
Proof
    rpt gen_tac >> strip_tac >>
    drule_then assume_tac wf_memoryless_channel_function_compose_channel_rep >>
    simp[function_compose_channel_def,memoryless_channel_ABS_components] >>
    simp[function_compose_channel_rep_def,
        mcdomain0_def,mccodomain0_def,mcevents0_def,mcsigma0_def,mcsigma_alt,mcchannel0_def]
QED

(* TODO: move *)
Theorem mcsigma0_alt:
    ∀W. mcsigma0 W = (mccodomain0 W,mcevents0 W)
Proof
    simp[mccodomain0_def,mcevents0_def,mcsigma0_def]
QED

Definition memoryless_channel_rep_cong_def:
    memoryless_channel_rep_cong Wp W ⇔
        mcdomain0 Wp = mcdomain0 W ∧ mcsigma0 Wp = mcsigma0 W ∧
        (∀x ys. x ∈ mcdomain0 W ∧ ys ∈ mcevents0 W ⇒ mcchannel0 Wp x ys = mcchannel0 W x ys)
End

(*
Theorem wf_memoryless_channel_cong:
    ∀W Wp. mcdomain0 Wp = mcdomain0 W ∧ mcsigma0 Wp = mcsigma0 W ∧
        (∀x ys. x ∈ mcdomain0 W ∧ ys ∈ mcevents0 W ⇒ mcchannel0 Wp x ys = mcchannel0 W x ys) ∧
        wf_memoryless_channel W ⇒
        wf_memoryless_channel Wp
Proof
    rw[wf_memoryless_channel_def,mcprob_space0_def] >> gs[mcsigma0_alt] >>
    irule $ iffLR prob_space_cong >> first_x_assum $ irule_at Any >>
    first_assum $ irule_at Any >> simp[]
QED

Theorem wf_memoryless_channel_XOR_fusion_channel_rep:
    ∀n W0 W1. discrete_mc W0 ∧ discrete_mc W1 ∧
        mcdomain W0 = GEN_LIST_SET n 𝕌(:BIT) ∧ mcdomain W1 = GEN_LIST_SET n 𝕌(:BIT) ⇒
        wf_memoryless_channel (XOR_fusion_channel_rep n W0 W1)
Proof
    rw[] >> irule wf_memoryless_channel_cong >>
    qabbrev_tac ‘f = (λx01. let x0 = TAKE n x01; x1 = DROP n x01 in (MAP2 BIT_XOR x0 x1) ++ x1)’ >>
    qexists ‘function_compose_channel_rep (basic_fusion_channel n W0 W1) f’ >>
    irule_at Any wf_memoryless_channel_function_compose_channel_rep >>
    ‘∀x0. x0 ∈ mcdomain W0 ⇒ LENGTH x0 = n’ by simp[GEN_LIST_SET_DEF] >>
    simp[function_compose_channel_rep_def,XOR_fusion_channel_rep_def,mcsigma_alt,
        basic_fusion_channel_components_discrete,mcevents0_def,mcsigma0_def,mcdomain0_def,mcchannel0_def] >>
    simp[iffLR discrete_mc_def,mcevents_discrete,general_sigma_POW_FINITE] >>
    simp[Abbr ‘f’,FUNSET] >> conj_tac
    >- (rw[general_cross_def,PULL_EXISTS] >> qexistsl [‘MAP2 BIT_XOR a b’,‘b’] >> simp[] >>
        gs[GEN_LIST_SET_DEF] >> metis_tac[TAKE_LENGTH_APPEND,DROP_LENGTH_APPEND]) >>
    rw[IN_POW] >>
    simp[basic_fusion_channel_def,wf_memoryless_channel_basic_fusion_channel_discrete,
        memoryless_channel_ABS_components] >>
    simp[basic_fusion_channel_rep_def,mcchannel0_def] >>
    pop_assum kall_tac >> gs[general_cross_def] >>
    ‘TAKE n (a ⧺ b) = a ∧ DROP n (a ⧺ b) = b’ by (
        gs[GEN_LIST_SET_DEF] >> metis_tac[TAKE_LENGTH_APPEND,DROP_LENGTH_APPEND]) >>
    simp[] >> ‘LENGTH (MAP2 BIT_XOR a b) = n’ by simp[LENGTH_MAP2] >>
    metis_tac[TAKE_LENGTH_APPEND,DROP_LENGTH_APPEND]
QED
*)

Theorem wf_memoryless_channel_cong:
    ∀W Wp. memoryless_channel_rep_cong Wp W ∧ wf_memoryless_channel W ⇒ wf_memoryless_channel Wp
Proof
    rw[wf_memoryless_channel_def,mcprob_space0_def,memoryless_channel_rep_cong_def] >>
    gs[mcsigma0_alt] >> irule $ iffLR prob_space_cong >> first_x_assum $ irule_at Any >>
    first_assum $ irule_at Any >> simp[]
QED

Definition polar_transform_step_def:
    polar_transform_step n l = (MAP2 BIT_XOR (TAKE n l) (DROP n l)) ++ (DROP n l)
End

Theorem polar_transform_step_split:
    ∀n a b. LENGTH a = n ⇒
        polar_transform_step n (a ++ b) = (MAP2 BIT_XOR a b) ++ b
Proof
    rw[polar_transform_step_def] >>
    simp[TAKE_LENGTH_APPEND,DROP_LENGTH_APPEND]
QED

Theorem XOR_fusion_function_compose_basic_fusion:
    ∀n W0 W1. discrete_mc W0 ∧ discrete_mc W1 ∧
        mcdomain W0 = GEN_LIST_SET n 𝕌(:BIT) ∧ mcdomain W1 = GEN_LIST_SET n 𝕌(:BIT) ⇒
        memoryless_channel_rep_cong (XOR_fusion_channel_rep n W0 W1)
            (function_compose_channel_rep (basic_fusion_channel n W0 W1) (polar_transform_step n))
Proof
    rw[] >> simp[memoryless_channel_rep_cong_def] >>
    ‘∀x0. x0 ∈ mcdomain W0 ⇒ LENGTH x0 = n’ by simp[GEN_LIST_SET_DEF] >>
    simp[function_compose_channel_rep_def,XOR_fusion_channel_rep_def,mcsigma_alt,
        basic_fusion_channel_components_discrete,mcevents0_def,mcsigma0_def,mcdomain0_def,mcchannel0_def] >>
    simp[iffLR discrete_mc_def,mcevents_discrete,general_sigma_POW_FINITE] >>
    simp[basic_fusion_channel_def,wf_memoryless_channel_basic_fusion_channel_discrete,
        memoryless_channel_ABS_components] >>
    simp[basic_fusion_channel_rep_def,mcchannel0_def] >>
    rw[IN_POW] >> gvs[general_cross_def,GEN_LIST_SET_DEF] >>
    simp[polar_transform_step_split,TAKE_LENGTH_APPEND,DROP_LENGTH_APPEND] >>
    ‘LENGTH a = LENGTH (MAP2 BIT_XOR a b)’ by simp[LENGTH_MAP2] >>
    pop_assum SUBST1_TAC >> simp[TAKE_LENGTH_APPEND,DROP_LENGTH_APPEND]
QED

Theorem wf_memoryless_channel_XOR_fusion_channel_rep:
    ∀n W0 W1. discrete_mc W0 ∧ discrete_mc W1 ∧
        mcdomain W0 = GEN_LIST_SET n 𝕌(:BIT) ∧ mcdomain W1 = GEN_LIST_SET n 𝕌(:BIT) ⇒
        wf_memoryless_channel (XOR_fusion_channel_rep n W0 W1)
Proof
    rw[] >> irule wf_memoryless_channel_cong >>
    irule_at Any XOR_fusion_function_compose_basic_fusion >> simp[] >>
    irule_at Any wf_memoryless_channel_function_compose_channel_rep >>
    ‘∀x0. x0 ∈ mcdomain W0 ⇒ LENGTH x0 = n’ by simp[GEN_LIST_SET_DEF] >>
    simp[basic_fusion_channel_components_discrete,FUNSET,general_cross_def,
        PULL_EXISTS,GEN_LIST_SET_DEF] >>
    rw[] >> pop_assum $ assume_tac o SYM >> simp[polar_transform_step_split] >>
    irule_at (Pos hd) EQ_REFL >> simp[LENGTH_MAP2]
QED

Theorem XOR_fusion_channel_components_discrete:
     ∀n W0 W1. discrete_mc W0 ∧ discrete_mc W1 ∧
        mcdomain W0 = GEN_LIST_SET n 𝕌(:BIT) ∧ mcdomain W1 = GEN_LIST_SET n 𝕌(:BIT) ⇒
        mcdomain (XOR_fusion_channel n W0 W1) = GEN_LIST_SET (2 * n) 𝕌(:BIT) ∧
        mccodomain (XOR_fusion_channel n W0 W1) = general_cross $++ (mccodomain W0) (mccodomain W1) ∧
        mcevents (XOR_fusion_channel n W0 W1) = POW (general_cross $++ (mccodomain W0) (mccodomain W1))
Proof
    rpt gen_tac >> strip_tac >>
    qspecl_then [‘n’,‘W0’,‘W1’] assume_tac wf_memoryless_channel_XOR_fusion_channel_rep >>
    gs[] >> simp[XOR_fusion_channel_def,memoryless_channel_ABS_components] >>
    simp[XOR_fusion_channel_rep_def,mcdomain0_def,mccodomain0_def,mcevents0_def,mcsigma0_def] >>
    simp[general_cross_APPEND_GEN_LIST_SET] >>
    simp[mcsigma_discrete,iffLR discrete_mc_def,general_sigma_POW_FINITE]
QED

(* Proof by Claude *)
Theorem discrete_mc_XOR_fusion_channel:
     ∀n W0 W1. discrete_mc W0 ∧ discrete_mc W1 ⇒
        mcdomain W0 = GEN_LIST_SET n 𝕌(:BIT) ∧ mcdomain W1 = GEN_LIST_SET n 𝕌(:BIT) ⇒
        discrete_mc (XOR_fusion_channel n W0 W1)
Proof
    rw[] >> simp[discrete_mc_def,XOR_fusion_channel_components_discrete,IN_POW] >>
    simp[iffLR discrete_mc_def,FINITE_general_cross,FINITE_GEN_LIST_SET,FINITE_UNIV_BIT]
QED

(* Proof by Claude *)
Theorem XOR_fusion_channel_prob_discrete:
     ∀splitin splitout W0 W1. discrete_mc W0 ∧ discrete_mc W1 ⇒
        mcdomain W0 = GEN_LIST_SET splitin 𝕌(:BIT) ∧ mcdomain W1 = GEN_LIST_SET splitin 𝕌(:BIT) ∧
        (∀y0. y0 ∈ mccodomain W0 ⇒ LENGTH y0 = splitout) ⇒
        (∀xl yl. xl ∈ mcdomain (XOR_fusion_channel splitin W0 W1) ∧
            yl ∈ mccodomain (XOR_fusion_channel splitin W0 W1) ⇒
            mcp (XOR_fusion_channel splitin W0 W1) xl yl =
                mcp W0 (MAP2 BIT_XOR (TAKE splitin xl) (DROP splitin xl)) (TAKE splitout yl) *
                mcp W1 (DROP splitin xl) (DROP splitout yl)) ∧
        (∀xl yls. xl ∈ mcdomain (XOR_fusion_channel splitin W0 W1) ∧
            yls ∈ mcevents (XOR_fusion_channel splitin W0 W1) ⇒
            mcchannel (XOR_fusion_channel splitin W0 W1) xl yls =
                ∑ (λyl. mcp W0 (MAP2 BIT_XOR (TAKE splitin xl) (DROP splitin xl)) (TAKE splitout yl) *
                        mcp W1 (DROP splitin xl) (DROP splitout yl)) yls)
Proof
    rpt gen_tac >> ntac 2 strip_tac >> reverse $ conj_asm1_tac
    >- (ho_match_mp_tac mc_mcchannel_sum_discrete' >>
        simp[discrete_mc_XOR_fusion_channel]) >>
    ‘wf_memoryless_channel (XOR_fusion_channel_rep splitin W0 W1)’ by
        simp[wf_memoryless_channel_XOR_fusion_channel_rep] >>
    simp[XOR_fusion_channel_components_discrete] >> rpt gen_tac >> strip_tac >>
    simp[mcp_def,XOR_fusion_channel_def,memoryless_channel_ABS_components] >>
    simp[XOR_fusion_channel_rep_def,mcchannel0_def] >>
    qspecl_then [‘splitout’,‘mcprob_space W0 (MAP2 BIT_XOR (TAKE splitin xl) (DROP splitin xl))’,
        ‘mcprob_space W1 (DROP splitin xl)’,‘{yl}’]
        mp_tac discrete_measure_space_general_prod_measure_APPEND_sum >>
    simp[measure_mcprob_space] >> disch_then irule >>
    ntac 2 $ irule_at Any $ cj 1 $ iffLR discrete_prob_space_alt >>
    ntac 2 $ irule_at Any $ discrete_mc_discrete_prob_space_channel >> simp[] >>
    simp[general_prod_measure_space_def,mcprob_space_alt,mcevents_discrete] >>
    simp[iffLR discrete_mc_def,general_sigma_POW_FINITE,IN_POW] >>
    gs[GEN_LIST_SET_DEF,LENGTH_MAP2]
QED

(*
Definition XOR_fusion_channel_rep_def:
    XOR_fusion_channel_rep splitn W0 W1 = (
        general_cross $++ (mcdomain W0) (mcdomain W1),
        general_sigma $++ (mcsigma W0) (mcsigma W1),
        (λx01. let x0 = TAKE splitn x01; x1 = DROP splitn x01 in
            general_prod_measure $++ (mcprob_space W0 (MAP2 BIT_XOR x0 x1)) (mcprob_space W1 x1)))
End

Definition XOR_fusion_channel_def:
    XOR_fusion_channel splitn W0 W1 = memoryless_channel_ABS (XOR_fusion_channel_rep splitn W0 W1)
End
*)

Definition XOR_power_channel_def:
    XOR_power_channel 0 W = list_lift_channel W ∧
    XOR_power_channel (SUC n) W =
        XOR_fusion_channel (2 ** n) (XOR_power_channel n W) (XOR_power_channel n W)
End

(*

*)

Definition polar_transform_def:
    polar_transform 0 l = l ∧
    polar_transform (SUC n) l =
        polar_transform n (MAP2 BIT_XOR (TAKE (2 ** n) l) (DROP (2 ** n) l)) ++
        polar_transform n (DROP (2 ** n) l)
End

(*
mcp W (EL i (polar_transform n xl)) (EL i yl)
*)

Definition discrete_uniform_measure_space_def:
    discrete_uniform_measure_space (S:α set) = (S, POW S,
        (λs:α set. extreal_of_num (CARD s) / extreal_of_num (CARD S)))
End

Definition BIT_msp_def:
    BIT_msp = discrete_uniform_measure_space (𝕌(:BIT))
End

(*
Definition XOR_power_channel_def:
    XOR_power_channel W 0 = list_lift_channel W ∧
    XOR_power_channel W (SUC n) =
        XOR_fusion_channel (XOR_power_channel W n) (XOR_power_channel W n)
End
*)

(*** Split Channels ***)

Datatype:
    POLE = POS | NEG
End

(* Prove wf *)
Definition negative_pole_channel_rep_def:
    negative_pole_channel_rep W = (
        mcdomain W,
        general_sigma $++ (mcsigma W) (mcsigma W),
        (λx0 ys.
            ((general_prod_measure $++
                (mccodomain W, mcevents W, mcchannel W x0)
                (mccodomain W, mcevents W, mcchannel W ZERO) ys) +
            (general_prod_measure $++
                (mccodomain W, mcevents W, mcchannel W (BIT_NOT x0))
                (mccodomain W, mcevents W, mcchannel W ONE) ys)) / 2))
End

Definition negative_pole_channel_def:
    negative_pole_channel W = memoryless_channel_ABS (negative_pole_channel_rep W)
End

(* Prove wf *)
Definition positive_pole_channel_rep_def:
    positive_pole_channel_rep W = (
        mcdomain W,
        general_sigma (CONS ∘ INL) (measurable_space BIT_msp) (general_sigma $++ (mcsigma W) (mcsigma W)),
        (λx1 x0ys. ∫⁺ BIT_msp (λx0.
            ∫⁺ (general_prod_measure_space $++
                (mccodomain W, mcevents W, mcchannel W (BIT_XOR x0 x1))
                (mccodomain W, mcevents W, mcchannel W x1))
                (λys. 𝟙 x0ys ((INL x0)::ys)))))
End

Definition positive_pole_channel_def:
    positive_pole_channel W = memoryless_channel_ABS (positive_pole_channel_rep W)
End

(*
  Note that this leads to a "backwards" polarisation list, e.g.,
  W--+, which is ((W-)-)+ has polarisation list POS::(NEG::(NEG::[]))
*)
Definition pole_channel_def:
    pole_channel [] W = list_lift_range_channel (INR_lift_channel W) ∧
    pole_channel (NEG::polet) W = negative_pole_channel (pole_channel polet W) ∧
    pole_channel (POS::polet) W = positive_pole_channel (pole_channel polet W)
End

(* conecting to encoding *)

val _ = export_theory();
